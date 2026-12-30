// KnowledgeIndex incremental updates, pooling, cone narrowing, and connected-component filtering.

use super::*;

impl KnowledgeIndex {
    pub(crate) fn new(graph: &Graph, tables: &MachineTables) -> Checked<Self> {
        Ok(Self::from_shared(std::sync::Arc::new(
            SharedKnowledgeIndex::new(graph, tables)?,
        )))
    }

    #[inline]
    pub(crate) fn is_clean(&self) -> bool {
        self.shared.bad_rows.is_empty()
    }

    #[inline]
    pub(crate) fn is_oversized(&self) -> bool {
        self.shared.rows.len() > 4096 || self.shared.val_rows.len() > 16384
    }

    /// Appends one newly added `BlockEntry` knowledge row into this uniquely-owned
    /// index without rebuilding the CSR tables. Returns `Ok(false)` when a full
    /// rebuild is required (e.g. shared `Arc`, unseen `ValueId` or `CaseSubject`).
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
        if shared.rows.len() + 1 != tables.knowledge.len() {
            return Ok(false);
        }
        let Some(knowledge_row) = tables.knowledge.get(row) else {
            return Ok(false);
        };
        if knowledge_row.available_from != ProgramPoint::BlockEntry(block) {
            return Ok(false);
        }
        let Some((values, cases, raw_complete)) = tables
            .propositions
            .dependency_inputs(knowledge_row.proposition)
            .filter(|(values, _, _)| {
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
        let fact = knowledge_row.proposition;
        let features = tables
            .propositions
            .features(fact)
            .expect("validated inputs");
        let (is_axiom, defined) = definition(tables, knowledge_row, values);
        if is_axiom || defined.is_some() {
            return Ok(false);
        }
        let mut dense_vals = Vec::with_capacity(values.len());
        let mut pending_new_vals: Vec<(ValueId, usize)> = Vec::new();
        let dense_limit = (shared.values.len() + values.len()) * 4 + 64;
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
                    (shared.values.len() + pending_index) as u32
                } else {
                    let assigned = (shared.values.len() + pending_new_vals.len()) as u32;
                    pending_new_vals.push((value, slot));
                    assigned
                };
                dense_vals.push(next_dense);
            } else {
                return Ok(false);
            }
        }
        let mut dense_cases = Vec::with_capacity(cases.len());
        let mut pending_new_cases: Vec<(u32, usize)> = Vec::new();
        let case_dense_limit = (shared.case_subjects.len() + cases.len()) * 4 + 64;
        let can_register_dense_case =
            !shared.case_dense.is_empty() || shared.case_subjects.is_empty();
        for &subject_row in cases {
            if let Some(dense_case) = shared.lookup_case(subject_row) {
                dense_cases.push(dense_case);
            } else if can_register_dense_case && (subject_row as usize) < case_dense_limit {
                let slot = subject_row as usize;
                let next_dense = if let Some(pending_index) = pending_new_cases
                    .iter()
                    .position(|(seen, _)| *seen == subject_row)
                {
                    (shared.case_subjects.len() + pending_index) as u32
                } else {
                    let assigned = (shared.case_subjects.len() + pending_new_cases.len()) as u32;
                    pending_new_cases.push((subject_row, slot));
                    assigned
                };
                dense_cases.push(next_dense);
            } else {
                return Ok(false);
            }
        }
        let has_symbolic_app = features.symbolic_application;
        let complete = raw_complete && !has_symbolic_app;
        let row_index = u32::try_from(shared.rows.len()).unwrap_or(u32::MAX);
        if row_index == u32::MAX {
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
                let dense = shared.values.len() as u32;
                shared.values.push(IndexedValue {
                    constrained: false,
                    extra: arena::Handle::invalid(),
                    id: value,
                    direct_rows: (0, 0),
                    cone_rows: (0, 0),
                });
                shared.val_dense[slot] = dense;
            }
        }
        if !pending_new_cases.is_empty() {
            let max_slot = pending_new_cases
                .iter()
                .map(|(_, slot)| *slot)
                .max()
                .unwrap_or(0);
            if max_slot >= shared.case_dense.len() {
                shared.case_dense.resize(max_slot + 1, u32::MAX);
            }
            for (subject_row, slot) in pending_new_cases {
                let dense_case = shared.case_subjects.len() as u32;
                shared.case_subjects.push(IndexedCaseSubject {
                    extra: arena::Handle::invalid(),
                    subject_row,
                    direct_rows: (0, 0),
                });
                shared.case_dense[slot] = dense_case;
            }
        }
        let val_start = shared.row_vals.len() as u32;
        shared.row_vals.extend(dense_vals);
        let val_end = shared.row_vals.len() as u32;
        let case_start = shared.row_cases.len() as u32;
        shared.row_cases.extend(dense_cases);
        let case_end = shared.row_cases.len() as u32;
        let mut flags = 0u8;
        if features.cpu_supports {
            flags |= ROW_FLAG_CPU_SUPPORTS;
        }
        if !complete {
            flags |= ROW_FLAG_IS_INCOMPLETE;
        }
        shared.expanded.include(fact);
        let defined = join_definition(graph, tables, knowledge_row)
            .filter(|_| complete)
            .and_then(|parameter| shared.lookup_val(parameter))
            .unwrap_or(u32::MAX);
        shared.rows.push(IndexedRow {
            defined,
            next_in_block: u32::MAX,
            id: row,
            fact: knowledge_row.proposition,
            available_from: knowledge_row.available_from,
            location: RowLocation::Block { block, position },
            val_range: (val_start, val_end),
            case_range: (case_start, case_end),
            flags,
            prop_hash: std::sync::atomic::AtomicU64::new(0),
        });
        if !complete {
            shared.has_incomplete_rows = true;
        }
        if !complete || (values.is_empty() && cases.is_empty()) {
            shared.always_kept.push(row_index);
        }
        let entry = &mut shared.blocks[SharedKnowledgeIndex::block_slot(block)];
        if entry.last_extra == u32::MAX {
            entry.first_extra = row_index;
        } else {
            shared.rows[entry.last_extra as usize].next_in_block = row_index;
        }
        entry.last_extra = row_index;
        shared.extra_rows.push(row_index);
        if complete {
            let operands = &shared.row_vals[val_start as usize..val_end as usize];
            for &value in operands {
                let head = &mut shared.values[value as usize].extra;
                *head = shared.links.append(RowLink {
                    row: row_index,
                    next: *head,
                });
            }
            for &subject in &shared.row_cases[case_start as usize..case_end as usize] {
                let head = &mut shared.case_subjects[subject as usize].extra;
                *head = shared.links.append(RowLink {
                    row: row_index,
                    next: *head,
                });
            }
            if (defined == u32::MAX
                && !matches!(knowledge_row.justification, Justification::FormalType))
                || (defined != u32::MAX && shared.values[defined as usize].constrained)
            {
                SharedKnowledgeIndex::propagate_constraints(
                    &mut shared.values,
                    &shared.rows,
                    &shared.row_vals,
                    &shared.val_rows,
                    &mut shared.links,
                    operands.to_vec(),
                    true,
                );
            }
        }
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
        let (reused_shared, scratch, goal_vals, goal_cases) = match previous {
            Some(index) => (
                std::sync::Arc::try_unwrap(index.shared).ok(),
                index.scratch,
                index.goal_vals,
                index.goal_cases,
            ),
            None => (None, NarrowingScratch::new(), Vec::new(), Vec::new()),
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
            goal_cases,
        })
    }

    /// Checks out the worker's explicit recycled `KnowledgeIndex` and rebuilds it
    /// in place over `(graph, tables)` without reusing cross-machine `PropId`s.
    pub(crate) fn checkout_from(
        scratch: &mut crate::CheckingScratch,
        graph: &Graph,
        tables: &MachineTables,
    ) -> Checked<Self> {
        let previous = scratch.take_knowledge();
        Self::rebuild_with_mode(previous, graph, tables, false)
    }
}

impl KnowledgeIndex {
    pub(crate) fn shared_handle(&self) -> std::sync::Arc<SharedKnowledgeIndex> {
        std::sync::Arc::clone(&self.shared)
    }

    pub(crate) fn from_shared(shared: std::sync::Arc<SharedKnowledgeIndex>) -> Self {
        Self {
            shared,
            scratch: NarrowingScratch::new(),
            goal_vals: Vec::new(),
            goal_cases: Vec::new(),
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
        Ok(self
            .shared
            .materialize_borrowed(tables, &self.scratch.kept_rows))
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
        let used_slot = (used_block.get() - 1) as usize;
        for slot in shared.trail.path(used_slot) {
            let rows = shared.block_rows_of(slot);
            if slot == used_slot {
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
        let has_extra_seed = self.shared.block_entry_extra_rows_of(slot).next().is_some();
        if edge_seeds.is_empty() && block_limit == 0 && !has_extra_seed {
            return Ok(None);
        }
        let shared = &*self.shared;
        let scratch = &mut self.scratch;
        scratch.begin(
            shared.values.len(),
            shared.case_subjects.len(),
            shared.rows.len(),
        );
        let edge_seeds = shared.edge_target_rows_of(slot);
        let block_rows = shared.block_rows_of(slot);
        let mut seeded_incomplete = false;
        let mut seed_row = |row_idx: u32| {
            if scratch.considered_rows.is_marked(row_idx) {
                return;
            }
            seeded_incomplete |= shared.rows[row_idx as usize].is_incomplete();
            scratch.keep(row_idx);
            scratch.reach_values(shared.row_values(row_idx));
            scratch.reach_cases(shared.row_cases(row_idx));
        };
        for &row_idx in edge_seeds {
            seed_row(row_idx);
        }
        for row in &block_rows[..block_limit] {
            seed_row(row.row_idx);
        }
        for row in shared.block_entry_extra_rows_of(slot) {
            seed_row(row);
        }
        let seed_ids: Vec<KnowledgeId> = scratch
            .kept_rows
            .iter()
            .filter_map(|&row_idx| {
                let row = &shared.rows[row_idx as usize];
                (!row.is_axiom()).then_some(row.id)
            })
            .collect();
        let (use_cone, value_rows) = shared.adjacency(true);
        NarrowingWalk {
            shared,
            use_point: UsePoint::locate(graph, point)?,
            use_cone,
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
        let known = shared.materialize_borrowed(tables, &scratch.kept_rows);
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
    ) -> Checked<BorrowedNarrowedKnowledge<'_>> {
        self.narrowed_with_adjacency(
            graph,
            tables,
            id,
            concerns,
            point,
            goal,
            false,
            std::convert::identity,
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
            Proposition::clone,
        )
    }

    pub(in crate::discharge) fn check_bad_rows(
        &self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
    ) -> Checked<()> {
        self.shared
            .check_bad_rows(graph, tables, id, concerns, point)
    }

    pub(in crate::discharge) fn borrowed_cone(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        goal: &Proposition,
    ) -> Checked<BorrowedNarrowedKnowledge<'_>> {
        self.narrowed_with_adjacency(
            graph,
            tables,
            id,
            concerns,
            point,
            goal,
            true,
            std::convert::identity,
            std::convert::identity,
        )
    }

    /// Keeps the dominating rows connected to `self.goal_vals` and `self.goal_cases`.
    pub(super) fn narrow_to_goal_values(
        &mut self,
        graph: &Graph,
        point: ProgramPoint,
        use_cone: bool,
    ) -> Checked<()> {
        let shared = &*self.shared;
        let scratch = &mut self.scratch;
        scratch.begin(
            shared.values.len(),
            shared.case_subjects.len(),
            shared.rows.len(),
        );
        for &value in &self.goal_vals {
            if let Some(dense) = shared.lookup_val(value) {
                scratch.reach_values(&[dense]);
            }
        }
        for &subject_row in &self.goal_cases {
            if let Some(dense_case) = shared.lookup_case(subject_row) {
                scratch.reach_cases(&[dense_case]);
            }
        }
        let (use_cone, value_rows) = shared.adjacency(use_cone);
        NarrowingWalk {
            shared,
            use_point: UsePoint::locate(graph, point)?,
            use_cone,
            value_rows,
        }
        .close(scratch, false)
    }

    #[allow(clippy::too_many_arguments)]
    fn narrowed_with_adjacency<'a, Assumption, Axiom>(
        &'a mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        goal: &Proposition,
        use_cone: bool,
        assumption: impl Fn(&'a Proposition) -> Assumption,
        axiom: impl Fn(&'a Proposition) -> Axiom,
    ) -> Checked<NarrowedKnowledge<Assumption, Axiom>> {
        self.shared
            .check_bad_rows(graph, tables, id, concerns, point)?;
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        self.goal_vals.clear();
        self.goal_cases.clear();
        if !collect_goal_dependencies(goal, tables, &mut self.goal_vals, &mut self.goal_cases)
            || terminal_psi::PropositionFeatures::has_symbolic_application(goal)
        {
            self.collect_full_rows(graph, tables, id, concerns, point)?;
            return Ok(NarrowedKnowledge::All(self.shared.materialize(
                tables,
                &self.scratch.kept_rows,
                assumption,
                axiom,
            )));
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
        let hypotheses = shared.materialize(tables, &self.scratch.kept_rows, assumption, axiom);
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
        tables: &MachineTables,
        graph: &Graph,
        point: ProgramPoint,
    ) -> Checked<Option<BorrowedHypotheses<'_>>> {
        let shared = &*self.shared;
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        let mut disconnected = Vec::new();
        let used_slot = (used_block.get() - 1) as usize;
        for slot in shared.trail.path(used_slot) {
            let rows = shared.block_rows_of(slot);
            let limit = if slot == used_slot {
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
        }
        if let ProgramPoint::Edge(used_edge) = point {
            let start = shared
                .exact_edge_rows
                .partition_point(|&(edge, _)| edge < used_edge);
            for &(edge, row_idx) in &shared.exact_edge_rows[start..] {
                if edge != used_edge {
                    break;
                }
                let already_counted = match shared.rows[row_idx as usize].location {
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
                && graph.dominates(shared.rows[row_idx as usize].available_from, point)?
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
            if !self.goal_cases.is_empty()
                && disconnected
                    .iter()
                    .any(|&row_idx| shared.rows[row_idx as usize].is_incomplete())
            {
                return Ok(None);
            }
            self.scratch.reached_values.clear();
            self.scratch.reached_cases.clear();
            for &row_idx in &shared.always_kept {
                if self.scratch.kept_marks.is_marked(row_idx) {
                    for &value in shared.row_values(row_idx) {
                        self.scratch.reached_values.mark(value);
                    }
                    for &case_subject in shared.row_cases(row_idx) {
                        self.scratch.reached_cases.mark(case_subject);
                    }
                }
            }
            if disconnected.iter().any(|&row_idx| {
                self.scratch.reaches_any(shared.row_values(row_idx))
                    || self.scratch.reaches_any_case(shared.row_cases(row_idx))
            }) {
                return Ok(None);
            }
        }
        if disconnected.len() > 1 && !disconnected.is_sorted() {
            disconnected.sort_unstable();
        }
        filter_invalidated_cpu_supports(shared, graph, used_block, used_pos, &mut disconnected);
        // Prune dead defining axioms (`v == rhs` where `v` occurs nowhere else
        // in `disconnected` and is not referenced by `rhs`) via a linear peel.
        // Eliminating an unconstrained fresh SSA definition is equisatisfiable
        // for `Falsehood` and avoids building a Prover over 1000+ dead op rows.
        if disconnected.len() >= 8 {
            let dense_value_count = shared.values.len();
            if dense_value_count > 0 {
                let mut value_use_count = vec![0u32; dense_value_count];
                let mut value_def_pos = vec![u32::MAX; dense_value_count];
                let mut row_defined_dense = vec![u32::MAX; disconnected.len()];
                for (pos, &row_idx) in disconnected.iter().enumerate() {
                    let row_slot = row_idx as usize;
                    for &dense_val in shared.row_values(row_idx) {
                        let slot = dense_val as usize;
                        if slot < dense_value_count {
                            value_use_count[slot] = value_use_count[slot].saturating_add(1);
                        }
                    }
                    let row = &shared.rows[row_slot];
                    if row.is_axiom()
                        && !row.is_incomplete()
                        && let Some(id) = tables.propositions.equal_lhs_value_not_in_rhs(row.fact)
                        && let Some(dense_lhs) = shared.lookup_val(id)
                        && (dense_lhs as usize) < dense_value_count
                    {
                        row_defined_dense[pos] = dense_lhs;
                        let lhs_slot = dense_lhs as usize;
                        if value_def_pos[lhs_slot] == u32::MAX {
                            value_def_pos[lhs_slot] = pos as u32;
                        } else {
                            // Multiple defining axioms for the same LHS value: keep both.
                            value_def_pos[lhs_slot] = u32::MAX - 1;
                        }
                    }
                }
                let mut peeled = vec![false; disconnected.len()];
                let mut peel_queue: Vec<usize> = Vec::new();
                for (pos, &dense_lhs) in row_defined_dense.iter().enumerate() {
                    if dense_lhs != u32::MAX {
                        let lhs_slot = dense_lhs as usize;
                        if value_def_pos[lhs_slot] == pos as u32 && value_use_count[lhs_slot] == 1 {
                            peeled[pos] = true;
                            peel_queue.push(pos);
                        }
                    }
                }
                while let Some(pos) = peel_queue.pop() {
                    let row_idx = disconnected[pos];
                    for &dense_val in shared.row_values(row_idx) {
                        let slot = dense_val as usize;
                        if slot < dense_value_count && value_use_count[slot] > 0 {
                            value_use_count[slot] -= 1;
                            if value_use_count[slot] == 1 {
                                let def_pos = value_def_pos[slot];
                                if def_pos < u32::MAX - 1 {
                                    let def_index = def_pos as usize;
                                    if !peeled[def_index] {
                                        peeled[def_index] = true;
                                        peel_queue.push(def_index);
                                    }
                                }
                            }
                        }
                    }
                }
                if peeled.iter().any(|&dropped| dropped) {
                    let mut write_pos = 0usize;
                    for read_pos in 0..disconnected.len() {
                        if !peeled[read_pos] {
                            disconnected[write_pos] = disconnected[read_pos];
                            write_pos += 1;
                        }
                    }
                    disconnected.truncate(write_pos);
                }
            }
        }
        Ok(Some(
            self.shared.materialize_borrowed(tables, &disconnected),
        ))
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
        self.goal_cases.clear();
        self.goal_vals.extend_from_slice(values);
        self.narrow_to_goal_values(graph, point, false)?;
        filter_invalidated_cpu_supports(
            &self.shared,
            graph,
            used_block,
            used_pos,
            &mut self.scratch.kept_rows,
        );
        Ok(self
            .shared
            .materialize_borrowed(tables, &self.scratch.kept_rows))
    }
}

impl SharedKnowledgeIndex {
    pub(in crate::discharge) fn can_verify_hint_directly(&self, graph: &Graph) -> bool {
        self.bad_rows.is_empty() && !graph.has_vector_control_writes()
    }

    #[inline]
    pub(in crate::discharge) fn row_proposition<'a>(
        &'a self,
        tables: &MachineTables,
        row_idx: u32,
    ) -> &'a Proposition {
        self.expanded
            .resolve(tables, self.rows[row_idx as usize].fact)
    }

    #[inline]
    pub(in crate::discharge) fn row_knowledge_id(&self, row_idx: u32) -> KnowledgeId {
        self.rows[row_idx as usize].id
    }

    /// Finds a dominating row in this index whose proposition equals `needed`
    /// and matches `want_axiom`. Returns `None` when no dominating row matches.
    pub(in crate::discharge) fn find_dominating_row_for_proposition(
        &self,
        graph: &Graph,
        tables: &MachineTables,
        point: ProgramPoint,
        used_block: BlockId,
        used_pos: usize,
        used_dom: &terminal_semantics::control_graph::DominanceInterval,
        needed: &Proposition,
        _needed_hash: u64,
        want_axiom: bool,
    ) -> Checked<Option<u32>> {
        let Some(needed_id) = tables.propositions.lookup_existing(needed) else {
            return Ok(None);
        };
        let Some((values, cases, complete)) = tables.propositions.dependency_inputs(needed_id)
        else {
            return Ok(None);
        };
        let check_row = |row_idx: u32| -> Checked<Option<u32>> {
            let row_slot = row_idx as usize;
            let row = &self.rows[row_slot];
            if row.is_axiom() != want_axiom {
                return Ok(None);
            }
            if row.fact != needed_id
                || !self.dominates_row(graph, row_slot, point, used_block, used_pos, used_dom)?
            {
                return Ok(None);
            }
            Ok(Some(row_idx))
        };
        if complete && (!values.is_empty() || !cases.is_empty()) {
            #[derive(Clone, Copy)]
            enum CandidateSlice {
                Values(u32, u32),
                Cases(u32, u32),
            }
            let slice_len = |candidate: CandidateSlice| match candidate {
                CandidateSlice::Values(start, end) | CandidateSlice::Cases(start, end) => {
                    end - start
                }
            };
            let mut best_slice: Option<CandidateSlice> = None;
            let mut all_present = true;
            for &value in values {
                let Some(dense) = self.lookup_val(value) else {
                    all_present = false;
                    break;
                };
                let (start, end) = self.values[dense as usize].direct_rows;
                let candidate = CandidateSlice::Values(start, end);
                if !matches!(best_slice, Some(existing) if end - start >= slice_len(existing)) {
                    best_slice = Some(candidate);
                }
            }
            if all_present {
                for &subject_row in cases {
                    let Some(dense_case) = self.lookup_case(subject_row) else {
                        all_present = false;
                        break;
                    };
                    let (start, end) = self.case_subjects[dense_case as usize].direct_rows;
                    let candidate = CandidateSlice::Cases(start, end);
                    if !matches!(best_slice, Some(existing) if end - start >= slice_len(existing)) {
                        best_slice = Some(candidate);
                    }
                }
            }
            if all_present {
                if let Some(selected) = best_slice {
                    let entries = match selected {
                        CandidateSlice::Values(start, end) => {
                            &self.val_rows[start as usize..end as usize]
                        }
                        CandidateSlice::Cases(start, end) => {
                            &self.case_rows[start as usize..end as usize]
                        }
                    };
                    for entry in entries {
                        if let Some(found) = check_row(entry.row_idx)? {
                            return Ok(Some(found));
                        }
                    }
                }
                for &row_idx in &self.extra_rows {
                    if let Some(found) = check_row(row_idx)? {
                        return Ok(Some(found));
                    }
                }
            }
            if self.has_incomplete_rows {
                for &row_idx in &self.always_kept {
                    if let Some(found) = check_row(row_idx)? {
                        return Ok(Some(found));
                    }
                }
            }
            Ok(None)
        } else {
            for &row_idx in &self.always_kept {
                if let Some(found) = check_row(row_idx)? {
                    return Ok(Some(found));
                }
            }
            for &row_idx in &self.extra_rows {
                if let Some(found) = check_row(row_idx)? {
                    return Ok(Some(found));
                }
            }
            Ok(None)
        }
    }

    /// Single-pass dominating lookup matching an atomic goal directly against a
    /// dominating row or nested conjunct (exact, symmetric equality, or integer
    /// order weakening) without materializing a cone or invoking `Prover`.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::discharge) fn find_dominating_proof_for_proposition(
        &self,
        graph: &Graph,
        tables: &MachineTables,
        point: ProgramPoint,
        used_block: BlockId,
        used_pos: usize,
        used_dom: &terminal_semantics::control_graph::DominanceInterval,
        needed: &Proposition,
        _needed_hash: u64,
    ) -> Checked<Option<DirectDominatingMatch>> {
        let facts = &tables.propositions;
        let needed_id = facts.lookup_existing(needed);
        let mut inline_vals = [ValueId::new(1).expect("nonzero ValueId"); 8];
        let mut inline_len = 0usize;
        let mut overflow_vals: Vec<ValueId> = Vec::new();
        let mut inline_cases = [0u32; 4];
        let mut inline_case_len = 0usize;
        let mut overflow_cases: Vec<u32> = Vec::new();
        let complete = if let Some(prop_id) = needed_id
            && let Some((values, cases, complete)) = facts.dependency_inputs(prop_id)
        {
            for &value in values {
                if overflow_vals.is_empty() && inline_len < inline_vals.len() {
                    inline_vals[inline_len] = value;
                    inline_len += 1;
                } else {
                    overflow_vals.push(value);
                }
            }
            for &subject_row in cases {
                if overflow_cases.is_empty() && inline_case_len < inline_cases.len() {
                    inline_cases[inline_case_len] = subject_row;
                    inline_case_len += 1;
                } else {
                    overflow_cases.push(subject_row);
                }
            }
            complete
        } else {
            let mut walked_vals = Vec::new();
            let mut walked_cases = Vec::new();
            let ok = collect_goal_dependencies(needed, tables, &mut walked_vals, &mut walked_cases);
            for value in walked_vals {
                if overflow_vals.is_empty() && inline_len < inline_vals.len() {
                    inline_vals[inline_len] = value;
                    inline_len += 1;
                } else {
                    overflow_vals.push(value);
                }
            }
            for subject_row in walked_cases {
                if overflow_cases.is_empty() && inline_case_len < inline_cases.len() {
                    inline_cases[inline_case_len] = subject_row;
                    inline_case_len += 1;
                } else {
                    overflow_cases.push(subject_row);
                }
            }
            ok
        };
        let want_weaken_int = if let Proposition::LessOrEqual(left, right) = needed
            && left.scalar_type() == right.scalar_type()
            && left
                .scalar_type()
                .as_integer()
                .is_some_and(|integer| !integer.is_address())
        {
            Some((left, right))
        } else {
            None
        };
        let want_sym_eq = if let Proposition::Equal(left, right) = needed
            && left != right
        {
            Some((left, right))
        } else {
            None
        };

        let operands = |(left, right): (&ScalarTerm, &ScalarTerm)| {
            Some((facts.lookup_scalar(left)?, facts.lookup_scalar(right)?))
        };
        let symmetric = want_sym_eq
            .and_then(operands)
            .map(|(left, right)| (right, left));
        let weakened = want_weaken_int.and_then(operands);
        let match_leaf = |candidate| {
            if Some(candidate) == needed_id {
                return Some(DirectMatchKind::Exact);
            }
            let view = facts.view(candidate)?;
            if symmetric.is_some() && view.equality() == symmetric {
                return Some(DirectMatchKind::Symmetric);
            }
            if weakened.is_some()
                && (view.strict_order() == weakened || view.equality() == weakened)
            {
                return Some(DirectMatchKind::Weakened);
            }
            None
        };

        fn match_conjunct_path(
            tables: &MachineTables,
            candidate: terminal_check_tables::PropId,
            match_leaf: &impl Fn(terminal_check_tables::PropId) -> Option<DirectMatchKind>,
            path: &mut [u16; 6],
            depth: usize,
            budget: &mut usize,
        ) -> Option<(DirectMatchKind, u8)> {
            *budget = budget.checked_sub(1)?;
            if let Some(kind) = match_leaf(candidate) {
                return Some((kind, depth as u8));
            }
            if depth < path.len()
                && let Some(parts) = tables.propositions.view(candidate)?.conjunction()
                && parts.len() <= u16::MAX as usize
            {
                for (index, &part) in parts.iter().enumerate() {
                    if *budget == 0 {
                        break;
                    }
                    path[depth] = index as u16;
                    if let Some(found) =
                        match_conjunct_path(tables, part, match_leaf, path, depth + 1, budget)
                    {
                        return Some(found);
                    }
                }
            }
            None
        }
        let mut best_derived: Option<DirectDominatingMatch> = None;
        let mut inspect_row = |row_idx: u32| -> Checked<Option<DirectDominatingMatch>> {
            let row_slot = row_idx as usize;
            let row = &self.rows[row_slot];
            let exact = Some(row.fact) == needed_id;
            if (!exact && best_derived.is_some())
                || !self.dominates_row(graph, row_slot, point, used_block, used_pos, used_dom)?
            {
                return Ok(None);
            }
            let mut path = [0; 6];
            let mut budget = 96;
            if let Some((kind, path_len)) =
                match_conjunct_path(tables, row.fact, &match_leaf, &mut path, 0, &mut budget)
            {
                let found = DirectDominatingMatch {
                    row_idx,
                    is_axiom: row.is_axiom(),
                    kind,
                    path_len,
                    path,
                };
                if exact {
                    return Ok(Some(found));
                }
                best_derived = Some(found);
            }
            Ok(None)
        };

        if complete && (inline_len > 0 || inline_case_len > 0) {
            #[derive(Clone, Copy)]
            enum CandidateSlice {
                Values(u32, u32),
                Cases(u32, u32),
            }
            let slice_len = |candidate: CandidateSlice| match candidate {
                CandidateSlice::Values(start, end) | CandidateSlice::Cases(start, end) => {
                    end - start
                }
            };
            let mut best_slice: Option<CandidateSlice> = None;
            let mut all_present = true;
            for &value in inline_vals[..inline_len].iter().chain(overflow_vals.iter()) {
                let Some(dense) = self.lookup_val(value) else {
                    all_present = false;
                    break;
                };
                let (start, end) = self.values[dense as usize].direct_rows;
                let candidate = CandidateSlice::Values(start, end);
                if !matches!(best_slice, Some(existing) if end - start >= slice_len(existing)) {
                    best_slice = Some(candidate);
                }
            }
            if all_present {
                for &subject_row in inline_cases[..inline_case_len]
                    .iter()
                    .chain(overflow_cases.iter())
                {
                    let Some(dense_case) = self.lookup_case(subject_row) else {
                        all_present = false;
                        break;
                    };
                    let (start, end) = self.case_subjects[dense_case as usize].direct_rows;
                    let candidate = CandidateSlice::Cases(start, end);
                    if !matches!(best_slice, Some(existing) if end - start >= slice_len(existing)) {
                        best_slice = Some(candidate);
                    }
                }
            }
            if all_present {
                if let Some(selected) = best_slice {
                    let entries = match selected {
                        CandidateSlice::Values(start, end) => {
                            &self.val_rows[start as usize..end as usize]
                        }
                        CandidateSlice::Cases(start, end) => {
                            &self.case_rows[start as usize..end as usize]
                        }
                    };
                    for entry in entries {
                        if let Some(exact) = inspect_row(entry.row_idx)? {
                            return Ok(Some(exact));
                        }
                    }
                }
                for &row_idx in &self.extra_rows {
                    if let Some(exact) = inspect_row(row_idx)? {
                        return Ok(Some(exact));
                    }
                }
            }
            if self.has_incomplete_rows {
                for &row_idx in &self.always_kept {
                    if let Some(exact) = inspect_row(row_idx)? {
                        return Ok(Some(exact));
                    }
                }
            }
            Ok(best_derived)
        } else {
            for &row_idx in &self.always_kept {
                if let Some(exact) = inspect_row(row_idx)? {
                    return Ok(Some(exact));
                }
            }
            for &row_idx in &self.extra_rows {
                if let Some(exact) = inspect_row(row_idx)? {
                    return Ok(Some(exact));
                }
            }
            Ok(best_derived)
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::discharge) fn find_exact_dominating_row_of_kind(
        &self,
        graph: &Graph,
        tables: &MachineTables,
        point: ProgramPoint,
        used_block: BlockId,
        used_pos: usize,
        used_dom: &terminal_semantics::control_graph::DominanceInterval,
        needed: &Proposition,
        needed_hash: u64,
        want_axiom: bool,
    ) -> Checked<Option<KnowledgeId>> {
        let index = self.find_dominating_row_for_proposition(
            graph,
            tables,
            point,
            used_block,
            used_pos,
            used_dom,
            needed,
            needed_hash,
            want_axiom,
        )?;
        Ok(index.map(|row| self.row_knowledge_id(row)))
    }

    /// Resolves Pass 1's exact compacted `(assumptions, axioms)` against Pass 2's
    /// dominating rows in O(|needed|) without materializing a cone or running the
    /// proof searcher. Returns `Ok(None)` on any missing row so the caller fails
    /// closed into the ordinary proof path.
    pub(in crate::discharge) fn verify_hint_directly<'a>(
        &'a self,
        graph: &Graph,
        tables: &MachineTables,
        point: ProgramPoint,
        needed_assumptions: &[Proposition],
        needed_assumption_hashes: &[u64],
        needed_axioms: &[Proposition],
        needed_axiom_hashes: &[u64],
    ) -> Checked<Option<BorrowedHypotheses<'a>>> {
        if !self.can_verify_hint_directly(graph) {
            return Ok(None);
        }
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        let mut assumption_rows = Vec::with_capacity(needed_assumptions.len());
        let mut assumptions = Vec::with_capacity(needed_assumptions.len());
        for (needed, &needed_hash) in needed_assumptions.iter().zip(needed_assumption_hashes) {
            let Some(row_idx) = self.find_dominating_row_for_proposition(
                graph,
                tables,
                point,
                used_block,
                used_pos,
                used_dom,
                needed,
                needed_hash,
                false,
            )?
            else {
                return Ok(None);
            };
            assumption_rows.push(self.row_knowledge_id(row_idx));
            assumptions.push(self.row_proposition(tables, row_idx));
        }
        let mut axiom_rows = Vec::with_capacity(needed_axioms.len());
        let mut axioms = Vec::with_capacity(needed_axioms.len());
        for (needed, &needed_hash) in needed_axioms.iter().zip(needed_axiom_hashes) {
            let Some(row_idx) = self.find_dominating_row_for_proposition(
                graph,
                tables,
                point,
                used_block,
                used_pos,
                used_dom,
                needed,
                needed_hash,
                true,
            )?
            else {
                return Ok(None);
            };
            axiom_rows.push(self.row_knowledge_id(row_idx));
            axioms.push(self.row_proposition(tables, row_idx));
        }
        Ok(Some(Hypotheses {
            assumption_rows,
            axiom_rows,
            assumptions,
            axioms,
        }))
    }

    /// Iterates over every dominating axiom row that mentions `value`,
    /// stopping early if `visit` returns `true`.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::discharge) fn for_each_dominating_axiom_mentioning<'a>(
        &'a self,
        graph: &Graph,
        tables: &'a MachineTables,
        point: ProgramPoint,
        used_block: BlockId,
        used_pos: usize,
        used_dom: &terminal_semantics::control_graph::DominanceInterval,
        value: ValueId,
        mut visit: impl FnMut(u32, &'a Proposition) -> bool,
    ) -> Checked<()> {
        let mut inspect = |row_idx: u32| -> Checked<bool> {
            let row_slot = row_idx as usize;
            if !self.rows[row_slot].is_axiom() {
                return Ok(false);
            }
            if !self.dominates_row(graph, row_slot, point, used_block, used_pos, used_dom)? {
                return Ok(false);
            }
            let prop = self.expanded.resolve(tables, self.rows[row_slot].fact);
            Ok(visit(row_idx, prop))
        };
        if let Some(dense) = self.lookup_val(value) {
            let (start, end) = self.values[dense as usize].direct_rows;
            for entry in &self.val_rows[start as usize..end as usize] {
                if inspect(entry.row_idx)? {
                    return Ok(());
                }
            }
        }
        for &row_idx in &self.extra_rows {
            if inspect(row_idx)? {
                return Ok(());
            }
        }
        if self.has_incomplete_rows {
            for &row_idx in &self.always_kept {
                if inspect(row_idx)? {
                    return Ok(());
                }
            }
        }
        Ok(())
    }
}

/// Collects `ValueId` and interned `StructuralCaseSubject` row dependencies of
/// `goal`, treating `StructuralCaseMembership` as completely tracked while
/// failing closed (`false`) on opaque predicates (`Atom`, `CpuSupports`,
/// `IeeeFloatComparison`, `ContentConservation`, structural reads, etc.).
fn collect_goal_dependencies(
    goal: &Proposition,
    tables: &MachineTables,
    goal_vals: &mut Vec<ValueId>,
    goal_cases: &mut Vec<u32>,
) -> bool {
    if let Some(prop_id) = tables.propositions.lookup_existing(goal)
        && let Some((values, cases, complete)) = tables.propositions.dependency_inputs(prop_id)
    {
        if !complete {
            return false;
        }
        goal_vals.extend_from_slice(values);
        goal_cases.extend_from_slice(cases);
        return true;
    }
    let mut pending = vec![goal];
    while let Some(current) = pending.pop() {
        match current {
            Proposition::Truth | Proposition::Falsehood => {}
            Proposition::StructuralCaseMembership { subject, .. } => {
                if let Some(subject_row) = tables.propositions.lookup_case_subject(subject) {
                    goal_cases.push(subject_row);
                }
            }
            Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                pending.extend(parts);
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                pending.push(premise);
                pending.push(conclusion);
            }
            Proposition::IsMere(inner)
            | Proposition::Squash(inner)
            | Proposition::Boxed(inner)
            | Proposition::Universal { body: inner, .. } => pending.push(inner),
            Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ContentConservation(_) => return false,
            Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {
                if !current.visit_value_ids(|value| goal_vals.push(value)) {
                    return false;
                }
            }
        }
    }
    true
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
