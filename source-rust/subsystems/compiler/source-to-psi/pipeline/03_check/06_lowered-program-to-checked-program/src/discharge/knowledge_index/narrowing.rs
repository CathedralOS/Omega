// KnowledgeIndex incremental updates, pooling, cone narrowing, and connected-component filtering.

use super::*;

impl KnowledgeIndex {
    pub(crate) fn new(graph: &Graph, tables: &MachineTables) -> Checked<Self> {
        Ok(Self::from_shared(std::sync::Arc::new(
            SharedKnowledgeIndex::new(graph, tables)?,
        )))
    }

    /// Appends one newly added `BlockEntry` knowledge row into this uniquely-owned
    /// index without rebuilding the CSR tables. Returns `Ok(false)` when a full
    /// rebuild is required (e.g. shared `Arc`, unseen `ValueId`, or overlay cap).
    pub(crate) fn try_push_block_entry_row(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        block: BlockId,
        row: KnowledgeId,
    ) -> Checked<bool> {
        let Some(shared) = std::sync::Arc::get_mut(&mut self.shared) else {
            return Ok(false);
        };
        if shared.extra_rows.len() >= 128 || shared.row_ids.len() + 1 != tables.knowledge.len() {
            return Ok(false);
        }
        let Some(knowledge_row) = tables.knowledge.get(row) else {
            return Ok(false);
        };
        if knowledge_row.available_from != ProgramPoint::BlockEntry(block) {
            return Ok(false);
        }
        let Some((values, raw_complete)) = tables
            .propositions
            .value_inputs(knowledge_row.proposition)
            .filter(|(values, _)| {
                !values.iter().any(|value| {
                    tables
                        .values
                        .get(*value)
                        .is_some_and(|row| row.rigid.is_some())
                })
            })
        else {
            return Ok(false);
        };
        let proposition = tables.propositions.get(knowledge_row.proposition);
        let (is_axiom, defined) = definition(tables, knowledge_row, proposition.as_ref(), values);
        if is_axiom || defined.is_some() {
            return Ok(false);
        }
        let mut dense_vals = Vec::with_capacity(values.len());
        let mut pending_new_vals: Vec<(ValueId, usize)> = Vec::new();
        let dense_limit = (shared.distinct_values.len() + values.len()) * 4 + 64;
        for &value in values {
            if let Some(dense) = shared.lookup_val(value) {
                dense_vals.push(dense);
            } else if !shared.val_dense.is_empty()
                && let Ok(slot) = usize::try_from(value.get() - 1)
                && slot < dense_limit
            {
                let next_dense = if let Some(pending_index) =
                    pending_new_vals.iter().position(|(seen, _)| *seen == value)
                {
                    (shared.distinct_values.len() + pending_index) as u32
                } else {
                    let assigned = (shared.distinct_values.len() + pending_new_vals.len()) as u32;
                    pending_new_vals.push((value, slot));
                    assigned
                };
                dense_vals.push(next_dense);
            } else {
                return Ok(false);
            }
        }
        let has_symbolic_app = proposition
            .as_ref()
            .is_some_and(proposition_has_symbolic_application);
        let complete = raw_complete && !has_symbolic_app;
        let row_idx = u32::try_from(shared.row_ids.len()).unwrap_or(u32::MAX);
        if row_idx == u32::MAX {
            return Ok(false);
        }
        let (_, position, _) = graph.locate_with_dominance_info(knowledge_row.available_from)?;
        if !pending_new_vals.is_empty() {
            let max_slot = pending_new_vals
                .iter()
                .map(|(_, slot)| *slot)
                .max()
                .unwrap_or(0);
            if max_slot >= shared.val_dense.len() {
                shared.val_dense.resize(max_slot + 1, u32::MAX);
            }
            for (value, slot) in pending_new_vals {
                let dense = shared.distinct_values.len() as u32;
                shared.distinct_values.push(value);
                shared.val_dense[slot] = dense;
                shared.val_row_ranges.push((0, 0));
                shared.cone_val_row_ranges.push((0, 0));
            }
        }
        let val_start = shared.row_vals.len() as u32;
        shared.row_vals.extend(dense_vals);
        let val_end = shared.row_vals.len() as u32;
        shared.row_ids.push(row);
        shared.row_facts.push(knowledge_row.proposition);
        shared.row_has_symbolic_app.push(has_symbolic_app);
        shared.row_points.push(knowledge_row.available_from);
        shared.row_is_axiom.push(false);
        shared.propositions.push(proposition);
        shared
            .row_prop_hashes
            .push(std::sync::atomic::AtomicU64::new(0));
        shared
            .row_locations
            .push(RowLocation::Block { block, position });
        shared.row_is_incomplete.push(!complete);
        shared.row_val_ranges.push((val_start, val_end));
        if !complete {
            shared.has_incomplete_rows = true;
        }
        if !complete || values.is_empty() {
            shared.always_kept.push(row_idx);
        }
        shared.extra_rows.push(row_idx);
        Ok(true)
    }

    pub(crate) fn rebuild_reusing(
        previous: Option<Self>,
        graph: &Graph,
        tables: &MachineTables,
    ) -> Checked<Self> {
        Self::rebuild_with_mode(previous, graph, tables, true)
    }

    pub(super) fn rebuild_with_mode(
        previous: Option<Self>,
        graph: &Graph,
        tables: &MachineTables,
        reuse_same_machine_propositions: bool,
    ) -> Checked<Self> {
        let (reused_shared, scratch, goal_vals) = match previous {
            Some(index) => (
                std::sync::Arc::try_unwrap(index.shared).ok(),
                index.scratch,
                index.goal_vals,
            ),
            None => (None, NarrowingScratch::new(), Vec::new()),
        };
        let shared = std::sync::Arc::new(SharedKnowledgeIndex::new_reusing(
            reused_shared,
            graph,
            tables,
            reuse_same_machine_propositions,
        )?);
        Ok(Self {
            shared,
            scratch,
            goal_vals,
        })
    }

    /// Checks out the calling thread's recycled `KnowledgeIndex` and rebuilds it
    /// in place over `(graph, tables)` without reusing cross-machine `FactId`s.
    pub(crate) fn checkout_pooled(graph: &Graph, tables: &MachineTables) -> Checked<Self> {
        let previous = KNOWLEDGE_INDEX_POOL.with(|slot| slot.borrow_mut().take());
        Self::rebuild_with_mode(previous, graph, tables, false)
    }

    /// Returns `self` to the calling thread's recycled `KnowledgeIndex` pool.
    pub(crate) fn return_pooled(self) {
        let _ = KNOWLEDGE_INDEX_POOL.try_with(|slot| {
            if let Ok(mut cell) = slot.try_borrow_mut()
                && cell.is_none()
            {
                *cell = Some(self);
            }
        });
    }
}

impl KnowledgeIndex {
    pub(crate) fn shared_handle(&self) -> std::sync::Arc<SharedKnowledgeIndex> {
        std::sync::Arc::clone(&self.shared)
    }

    pub(crate) fn save_kept_rows(&self) -> Vec<u32> {
        self.scratch.kept_rows.clone()
    }

    pub(crate) fn restore_kept_rows_borrowed(&mut self, saved: Vec<u32>) -> BorrowedHypotheses<'_> {
        self.scratch.kept_rows = saved;
        self.shared.materialize_borrowed(&self.scratch.kept_rows)
    }

    pub(crate) fn from_shared(shared: std::sync::Arc<SharedKnowledgeIndex>) -> Self {
        Self {
            shared,
            scratch: NarrowingScratch::new(),
            goal_vals: Vec::new(),
        }
    }

    pub(crate) fn full_borrowed(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
    ) -> Checked<BorrowedHypotheses<'_>> {
        self.collect_full_rows(graph, tables, id, concerns, point)?;
        Ok(self.shared.materialize_borrowed(&self.scratch.kept_rows))
    }

    pub(super) fn collect_full_rows(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
    ) -> Checked<()> {
        self.shared
            .check_bad_rows(graph, tables, id, concerns, point)?;
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        let shared = &*self.shared;
        self.scratch.kept_rows.clear();
        let mut cursor = Some(used_block);
        while let Some(block) = cursor {
            let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
            let rows = shared.block_rows_of(slot);
            if block == used_block {
                let limit = rows.partition_point(|row| row.position <= used_pos);
                for row in &rows[..limit] {
                    self.scratch.kept_rows.push(row.row_idx);
                }
            } else {
                for row in rows {
                    self.scratch.kept_rows.push(row.row_idx);
                }
            }
            for &row_idx in shared.edge_target_rows_of(slot) {
                self.scratch.kept_rows.push(row_idx);
            }
            cursor = graph.immediate_dominator(block)?;
        }
        if let ProgramPoint::Edge(edge) = point {
            let start = shared
                .exact_edge_rows
                .partition_point(|&(candidate, _)| candidate < edge);
            for &(candidate, row_idx) in &shared.exact_edge_rows[start..] {
                if candidate != edge {
                    break;
                }
                self.scratch.kept_rows.push(row_idx);
            }
        }
        for &row_idx in &shared.cleanup_rows {
            if shared.dominates_row(
                graph,
                row_idx as usize,
                point,
                used_block,
                used_pos,
                used_dom,
            )? {
                self.scratch.kept_rows.push(row_idx);
            }
        }
        for &row_idx in &shared.extra_rows {
            if shared.dominates_row(
                graph,
                row_idx as usize,
                point,
                used_block,
                used_pos,
                used_dom,
            )? {
                self.scratch.kept_rows.push(row_idx);
            }
        }
        if self.scratch.kept_rows.len() > 1 && !self.scratch.kept_rows.is_sorted() {
            self.scratch.kept_rows.sort_unstable();
        }
        filter_invalidated_cpu_supports(
            shared,
            graph,
            used_block,
            used_pos,
            &mut self.scratch.kept_rows,
        );
        Ok(())
    }

    /// Dominating hypotheses at `ProgramPoint::BlockEntry(block)` narrowed to
    /// the connected components of the knowledge rows introduced at `block`
    /// (dominating incoming edge rows and block-entry rows), plus `always_kept`
    /// ground rows. Returns `Ok(None)` when `block` introduces no new knowledge
    /// rows at all, so any contradiction at `block` would already hold before
    /// the branch.
    pub(crate) fn narrowed_borrowed_for_block_entry(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        block: BlockId,
    ) -> Checked<Option<(BorrowedHypotheses<'_>, Vec<usize>)>> {
        let point = ProgramPoint::BlockEntry(block);
        self.shared
            .check_bad_rows(graph, tables, id, concerns, point)?;
        let (used_block, used_pos, _) = graph.locate_with_dominance_info(point)?;
        let slot = usize::try_from(used_block.get() - 1).unwrap_or(usize::MAX);
        let edge_seeds = self.shared.edge_target_rows_of(slot);
        let block_rows = self.shared.block_rows_of(slot);
        let block_limit = block_rows.partition_point(|row| row.position <= used_pos);
        let has_extra_seed = self.shared.extra_rows.iter().any(|&row_idx| {
            matches!(
                self.shared.row_locations[row_idx as usize],
                RowLocation::Block { block: row_block, position } if row_block == used_block && position <= used_pos
            )
        });
        if edge_seeds.is_empty() && block_limit == 0 && !has_extra_seed {
            return Ok(None);
        }
        let shared = &*self.shared;
        let scratch = &mut self.scratch;
        scratch.begin(shared.distinct_values.len(), shared.row_ids.len());
        let edge_seeds = shared.edge_target_rows_of(slot);
        let block_rows = shared.block_rows_of(slot);
        let mut seeded_incomplete = false;
        let mut seed_row = |row_idx: u32| {
            if scratch.considered_rows.is_marked(row_idx) {
                return;
            }
            seeded_incomplete |= shared.row_is_incomplete[row_idx as usize];
            scratch.keep(row_idx);
            scratch.reach_values(shared.row_values(row_idx));
        };
        for &row_idx in edge_seeds {
            seed_row(row_idx);
        }
        for row in &block_rows[..block_limit] {
            seed_row(row.row_idx);
        }
        for &row_idx in &shared.extra_rows {
            if matches!(
                shared.row_locations[row_idx as usize],
                RowLocation::Block { block: row_block, position } if row_block == used_block && position <= used_pos
            ) {
                seed_row(row_idx);
            }
        }
        let seed_ids: Vec<KnowledgeId> = scratch
            .kept_rows
            .iter()
            .filter_map(|&row_idx| {
                (!shared.row_is_axiom[row_idx as usize]).then_some(shared.row_ids[row_idx as usize])
            })
            .collect();
        let (value_ranges, value_rows) = shared.adjacency(true);
        NarrowingWalk {
            shared,
            use_point: UsePoint::locate(graph, point)?,
            value_ranges,
            value_rows,
        }
        .close(scratch, seeded_incomplete)?;
        filter_invalidated_cpu_supports(
            shared,
            graph,
            used_block,
            used_pos,
            &mut scratch.kept_rows,
        );
        let known = shared.materialize_borrowed(&scratch.kept_rows);
        let mut seed_positions = Vec::with_capacity(seed_ids.len());
        for seed_id in seed_ids {
            if let Ok(seed_index) = known.assumption_rows.binary_search(&seed_id) {
                seed_positions.push(seed_index);
            } else if let Some(seed_index) =
                known.assumption_rows.iter().position(|&id| id == seed_id)
            {
                seed_positions.push(seed_index);
            }
        }
        Ok(Some((known, seed_positions)))
    }

    pub(crate) fn narrowed_or_full(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        goal: &Proposition,
    ) -> Checked<NarrowedKnowledge<&Proposition>> {
        self.narrowed_with_adjacency(
            graph,
            tables,
            id,
            concerns,
            point,
            goal,
            false,
            std::convert::identity,
        )
    }

    /// Dominating hypotheses in the backward cone of influence of `goal` (plus
    /// forward definitions that feed a constraint row and `always_kept` rows).
    /// Callers must fall back to `full` when this smaller slice does not prove
    /// `goal`; unlike `narrowed_or_full`, excluded rows are not guaranteed
    /// variable-disjoint from `goal`.
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) fn narrowed_cone(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        goal: &Proposition,
    ) -> Checked<NarrowedKnowledge> {
        self.narrowed_with_adjacency(
            graph,
            tables,
            id,
            concerns,
            point,
            goal,
            true,
            Proposition::clone,
        )
    }

    pub(in crate::discharge) fn borrowed_cone(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        goal: &Proposition,
    ) -> Checked<NarrowedKnowledge<&Proposition>> {
        self.narrowed_with_adjacency(
            graph,
            tables,
            id,
            concerns,
            point,
            goal,
            true,
            std::convert::identity,
        )
    }

    /// Keeps the dominating rows connected to `self.goal_vals`.
    pub(super) fn narrow_to_goal_values(
        &mut self,
        graph: &Graph,
        point: ProgramPoint,
        use_cone: bool,
    ) -> Checked<()> {
        let shared = &*self.shared;
        let scratch = &mut self.scratch;
        scratch.begin(shared.distinct_values.len(), shared.row_ids.len());
        for &value in &self.goal_vals {
            if let Some(dense) = shared.lookup_val(value) {
                scratch.reach_values(&[dense]);
            }
        }
        let (value_ranges, value_rows) = shared.adjacency(use_cone);
        NarrowingWalk {
            shared,
            use_point: UsePoint::locate(graph, point)?,
            value_ranges,
            value_rows,
        }
        .close(scratch, false)
    }

    fn narrowed_with_adjacency<'a, Assumption>(
        &'a mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        goal: &Proposition,
        use_cone: bool,
        assumption: impl Fn(&'a Proposition) -> Assumption,
    ) -> Checked<NarrowedKnowledge<Assumption>> {
        self.shared
            .check_bad_rows(graph, tables, id, concerns, point)?;
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        self.goal_vals.clear();
        if !goal.visit_value_ids(|value| self.goal_vals.push(value))
            || proposition_has_symbolic_application(goal)
        {
            self.collect_full_rows(graph, tables, id, concerns, point)?;
            return Ok(NarrowedKnowledge::All(
                self.shared.materialize(&self.scratch.kept_rows, assumption),
            ));
        }
        self.narrow_to_goal_values(graph, point, use_cone)?;
        let shared = &*self.shared;
        filter_invalidated_cpu_supports(
            shared,
            graph,
            used_block,
            used_pos,
            &mut self.scratch.kept_rows,
        );
        let total = shared.count_dominating(graph, point, used_block, used_pos, used_dom)?;
        let hypotheses = shared.materialize(&self.scratch.kept_rows, assumption);
        if self.scratch.kept_rows.len() < total {
            Ok(NarrowedKnowledge::Narrowed(hypotheses))
        } else {
            Ok(NarrowedKnowledge::All(hypotheses))
        }
    }

    /// Dominating hypotheses at `point` that were excluded by the immediately
    /// preceding `narrowed_or_full` call, when every excluded row is provably
    /// variable-disjoint from both `goal` and the narrowed component.
    ///
    /// Every incomplete or value-free row is in `shared.always_kept` and thus
    /// already in `self.scratch.kept_rows` when dominating; every excluded row therefore
    /// has complete `ValueId` inputs. Returns `Ok(None)` if any excluded row
    /// shares a `ValueId` with a dominating `always_kept` row, so the caller
    /// falls back to `full`.
    pub(crate) fn disconnected_from_last_narrow(
        &mut self,
        graph: &Graph,
        point: ProgramPoint,
    ) -> Checked<Option<BorrowedHypotheses<'_>>> {
        let shared = &*self.shared;
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        let mut disconnected = Vec::new();
        let mut cursor = Some(used_block);
        while let Some(block) = cursor {
            let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
            let rows = shared.block_rows_of(slot);
            let limit = if block == used_block {
                rows.partition_point(|row| row.position <= used_pos)
            } else {
                rows.len()
            };
            for row in &rows[..limit] {
                if !self.scratch.kept_marks.is_marked(row.row_idx) {
                    disconnected.push(row.row_idx);
                }
            }
            for &row_idx in shared.edge_target_rows_of(slot) {
                if !self.scratch.kept_marks.is_marked(row_idx) {
                    disconnected.push(row_idx);
                }
            }
            cursor = graph.immediate_dominator(block)?;
        }
        if let ProgramPoint::Edge(used_edge) = point {
            let start = shared
                .exact_edge_rows
                .partition_point(|&(edge, _)| edge < used_edge);
            for &(edge, row_idx) in &shared.exact_edge_rows[start..] {
                if edge != used_edge {
                    break;
                }
                let already_counted = match shared.row_locations[row_idx as usize] {
                    RowLocation::EdgeDominated { target } => {
                        graph.dominance_of(target)?.dominates(used_dom)
                    }
                    RowLocation::Block { .. } | RowLocation::ExactEdge | RowLocation::Cleanup => {
                        false
                    }
                };
                if !already_counted && !self.scratch.kept_marks.is_marked(row_idx) {
                    disconnected.push(row_idx);
                }
            }
        }
        for &row_idx in &shared.cleanup_rows {
            if !self.scratch.kept_marks.is_marked(row_idx)
                && graph.dominates(shared.row_points[row_idx as usize], point)?
            {
                disconnected.push(row_idx);
            }
        }
        for &row_idx in &shared.extra_rows {
            if !self.scratch.kept_marks.is_marked(row_idx)
                && shared.dominates_row(
                    graph,
                    row_idx as usize,
                    point,
                    used_block,
                    used_pos,
                    used_dom,
                )?
            {
                disconnected.push(row_idx);
            }
        }
        if shared.has_incomplete_rows && !disconnected.is_empty() {
            self.scratch.reached_values.clear();
            for &row_idx in &shared.always_kept {
                if self.scratch.kept_marks.is_marked(row_idx) {
                    for &value in shared.row_values(row_idx) {
                        self.scratch.reached_values.mark(value);
                    }
                }
            }
            if disconnected
                .iter()
                .any(|&row_idx| self.scratch.reaches_any(shared.row_values(row_idx)))
            {
                return Ok(None);
            }
        }
        if disconnected.len() > 1 && !disconnected.is_sorted() {
            disconnected.sort_unstable();
        }
        filter_invalidated_cpu_supports(shared, graph, used_block, used_pos, &mut disconnected);
        Ok(Some(self.shared.materialize_borrowed(&disconnected)))
    }

    /// The dominating hypotheses connected to `values` (plus value-free facts).
    /// Used by `joins::argument_bounds` and `result_summaries` so large
    /// machines do not build a `Prover` over hundreds of unrelated facts.
    pub(crate) fn narrowed_for_values(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        values: &[ValueId],
    ) -> Checked<BorrowedHypotheses<'_>> {
        self.shared
            .check_bad_rows(graph, tables, id, concerns, point)?;
        let (used_block, used_pos, _) = graph.locate_with_dominance_info(point)?;
        self.goal_vals.clear();
        self.goal_vals.extend_from_slice(values);
        self.narrow_to_goal_values(graph, point, false)?;
        filter_invalidated_cpu_supports(
            &self.shared,
            graph,
            used_block,
            used_pos,
            &mut self.scratch.kept_rows,
        );
        Ok(self.shared.materialize_borrowed(&self.scratch.kept_rows))
    }
}

/// The hypotheses that share a value with `goal`, directly or through a
/// chain of other hypotheses, plus every hypothesis that names no value.
/// `None` when that is all of them.
///
/// A long machine accumulates thousands of available facts (a layout plan
/// that fills a 64-entry record array has over 5,000), and the kernel
/// re-checks every proof evidence in the context of every premise it is given,
/// so passing all of them made each obligation cost time linear in the
/// machine's size. A fact whose values are disjoint from the goal's
/// component can only matter by contradicting the others; the caller keeps
/// that case by retrying with the full set. Dropping premises cannot make
/// the kernel accept more, and the evidence records exactly the rows used.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn connected(goal: &Proposition, hypotheses: &Hypotheses) -> Option<Hypotheses> {
    let premises = || hypotheses.assumptions.iter().chain(&hypotheses.axioms);
    // Dense indices for every value named anywhere, then one union-find
    // pass joining each premise's values.
    let mut values = Vec::new();
    let mut complete = Vec::with_capacity(hypotheses.assumptions.len() + hypotheses.axioms.len());
    for premise in premises() {
        complete.push(premise.visit_value_ids(|value| values.push(value)));
    }
    if !goal.visit_value_ids(|value| values.push(value)) {
        return None;
    }
    values.sort_unstable();
    values.dedup();
    let index = |value: ValueId| values.binary_search(&value).ok();
    let mut parent = (0..values.len()).collect::<Vec<_>>();
    fn root(parent: &mut [usize], mut node: usize) -> usize {
        while parent[node] != node {
            parent[node] = parent[parent[node]];
            node = parent[node];
        }
        node
    }
    for premise in premises() {
        let mut first = None;
        premise.visit_value_ids(|value| {
            let Some(node) = index(value) else { return };
            let node = root(&mut parent, node);
            match first {
                None => first = Some(node),
                Some(other) => parent[node] = root(&mut parent, other),
            }
        });
    }
    let mut goal_roots = Vec::new();
    goal.visit_value_ids(|value| {
        if let Some(node) = index(value) {
            goal_roots.push(root(&mut parent, node));
        }
    });
    goal_roots.sort_unstable();
    goal_roots.dedup();
    // A premise is kept when it names no value, could not be enumerated, or
    // names a value of the goal's component.
    let mut keep = |premise: &Proposition, complete: bool| {
        let mut named = false;
        let mut joined = false;
        premise.visit_value_ids(|value| {
            named = true;
            if let Some(node) = index(value) {
                joined |= goal_roots.binary_search(&root(&mut parent, node)).is_ok();
            }
        });
        !complete || !named || joined
    };
    let mut narrowed = Hypotheses {
        assumption_rows: Vec::new(),
        axiom_rows: Vec::new(),
        assumptions: Vec::new(),
        axioms: Vec::new(),
    };
    let (assumption_complete, axiom_complete) = complete.split_at(hypotheses.assumptions.len());
    for ((premise, row), complete) in hypotheses
        .assumptions
        .iter()
        .zip(&hypotheses.assumption_rows)
        .zip(assumption_complete)
    {
        if keep(premise, *complete) {
            narrowed.assumptions.push(premise.clone());
            narrowed.assumption_rows.push(*row);
        }
    }
    for ((premise, row), complete) in hypotheses
        .axioms
        .iter()
        .zip(&hypotheses.axiom_rows)
        .zip(axiom_complete)
    {
        if keep(premise, *complete) {
            narrowed.axioms.push(premise.clone());
            narrowed.axiom_rows.push(*row);
        }
    }
    (narrowed.assumptions.len() + narrowed.axioms.len()
        < hypotheses.assumptions.len() + hypotheses.axioms.len())
    .then_some(narrowed)
}
