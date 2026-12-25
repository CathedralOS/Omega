// SharedKnowledgeIndex construction, dominance counts, and hypothesis materialization.

use super::*;

impl SharedKnowledgeIndex {
    /// Computes and caches a nonzero hash for `row_id`'s proposition on first use.
    #[inline]
    pub(crate) fn row_prop_hash(&self, row_id: KnowledgeId, proposition: &Proposition) -> u64 {
        use std::hash::BuildHasher;
        if let Ok(row_slot) = usize::try_from(row_id.get() - 1)
            && self.row_ids.get(row_slot) == Some(&row_id)
            && let Some(slot) = self.row_prop_hashes.get(row_slot)
        {
            let cached = slot.load(std::sync::atomic::Ordering::Relaxed);
            if cached != 0 {
                return cached;
            }
            let hash = arena::BuildIndexHasher.hash_one(proposition) | 1;
            slot.store(hash, std::sync::atomic::Ordering::Relaxed);
            return hash;
        }
        arena::BuildIndexHasher.hash_one(proposition) | 1
    }

    pub(crate) fn new(graph: &Graph, tables: &MachineTables) -> Checked<Self> {
        Self::new_reusing(None, graph, tables, false)
    }

    pub(crate) fn new_reusing(
        mut previous: Option<Self>,
        graph: &Graph,
        tables: &MachineTables,
        reuse_same_machine_propositions: bool,
    ) -> Checked<Self> {
        #[cfg(feature = "publication-profile")]
        let _sample = crate::reports::profile::KNOWLEDGE.start(tables.knowledge.len());
        let block_count = graph.block_count();
        let row_count = tables.knowledge.len();
        let mut row_ids = Vec::with_capacity(row_count);
        let mut row_facts = Vec::with_capacity(row_count);
        let mut row_has_symbolic_app = Vec::with_capacity(row_count);
        let mut row_points = Vec::with_capacity(row_count);
        let mut row_is_axiom = Vec::with_capacity(row_count);
        let mut propositions = Vec::with_capacity(row_count);
        let mut row_prop_hashes = Vec::with_capacity(row_count);
        let mut row_locations = Vec::with_capacity(row_count);
        let mut bad_rows = Vec::new();
        let mut block_row_offsets = vec![0u32; block_count + 1];
        let mut raw_block_rows: Vec<(usize, BlockKnowledgeRow)> = Vec::with_capacity(row_count);
        let mut edge_target_offsets = vec![0u32; block_count + 1];
        let mut raw_edge_target_rows: Vec<(usize, u32)> = Vec::new();
        let mut exact_edge_rows = Vec::new();
        let mut cleanup_rows = Vec::new();
        let mut always_kept = Vec::new();
        let mut row_is_incomplete: Vec<bool> = Vec::with_capacity(row_count);
        let mut raw_row_vals: Vec<(ValueId, usize, usize, u32)> = Vec::new();
        let mut distinct_values = Vec::new();
        let mut row_def_raw: Vec<Option<ValueId>> = Vec::with_capacity(row_count);
        let mut row_seeds_constraint: Vec<bool> = Vec::with_capacity(row_count);
        let mut row_val_slices = Vec::with_capacity(row_count);
        let mut flat_raw_vals = Vec::new();
        let mut has_incomplete_rows = false;

        for (row_pos, (row, knowledge_row)) in tables.knowledge.iter().enumerate() {
            let row_idx = u32::try_from(row_pos).unwrap_or(u32::MAX);
            row_ids.push(row);
            row_facts.push(knowledge_row.proposition);
            row_points.push(knowledge_row.available_from);
            let inputs = tables
                .propositions
                .value_inputs(knowledge_row.proposition)
                .filter(|(values, _)| {
                    !values.iter().any(|value| {
                        tables
                            .values
                            .get(*value)
                            .is_some_and(|row| row.rigid.is_some())
                    })
                });
            if inputs.is_none() {
                bad_rows.push((row, knowledge_row.available_from));
            }
            let reused = if reuse_same_machine_propositions {
                previous.as_mut().and_then(|prev| {
                    if row_pos < prev.row_facts.len()
                        && prev.row_facts[row_pos] == knowledge_row.proposition
                    {
                        let prop = prev.propositions[row_pos].take();
                        let sym = prev.row_has_symbolic_app[row_pos];
                        let hash = prev.row_prop_hashes[row_pos]
                            .load(std::sync::atomic::Ordering::Relaxed);
                        Some((prop, sym, hash))
                    } else {
                        None
                    }
                })
            } else {
                None
            };
            let (proposition, has_symbolic_app, cached_hash) = match reused {
                Some((prop, sym, hash)) => (prop, sym, hash),
                None => {
                    let prop = tables.propositions.get(knowledge_row.proposition);
                    let sym = prop
                        .as_ref()
                        .is_some_and(proposition_has_symbolic_application);
                    (prop, sym, 0u64)
                }
            };
            row_has_symbolic_app.push(has_symbolic_app);
            let (is_axiom, defined) = definition(
                tables,
                knowledge_row,
                proposition.as_ref(),
                inputs.map_or(&[][..], |(values, _)| values),
            );
            row_is_axiom.push(is_axiom);
            let (location, sort_start, sort_pos) = match knowledge_row.available_from {
                ProgramPoint::BlockEntry(_) | ProgramPoint::AfterOperation(_) => {
                    let (block, position, dom) =
                        graph.locate_with_dominance_info(knowledge_row.available_from)?;
                    let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
                    block_row_offsets[slot + 1] += 1;
                    raw_block_rows.push((slot, BlockKnowledgeRow { position, row_idx }));
                    (
                        RowLocation::Block { block, position },
                        dom.traversal_start(),
                        position,
                    )
                }
                ProgramPoint::Edge(edge) => {
                    exact_edge_rows.push((edge, row_idx));
                    if let Some(target) = graph.edge_dominator(edge)? {
                        let slot = usize::try_from(target.get() - 1).unwrap_or(usize::MAX);
                        edge_target_offsets[slot + 1] += 1;
                        raw_edge_target_rows.push((slot, row_idx));
                        (RowLocation::EdgeDominated { target }, 0, 0)
                    } else {
                        (RowLocation::ExactEdge, 0, 0)
                    }
                }
                ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. } => {
                    cleanup_rows.push(row_idx);
                    (RowLocation::Cleanup, 0, 0)
                }
            };
            row_locations.push(location);
            let start = flat_raw_vals.len() as u32;
            if let Some((values, raw_complete)) = inputs {
                let complete = raw_complete && !has_symbolic_app;
                row_is_incomplete.push(!complete);
                if !complete {
                    has_incomplete_rows = true;
                }
                if !complete || values.is_empty() {
                    always_kept.push(row_idx);
                    for &value in values {
                        distinct_values.push(value);
                        flat_raw_vals.push(value);
                    }
                    row_def_raw.push(None);
                    row_seeds_constraint.push(false);
                } else {
                    for &value in values {
                        distinct_values.push(value);
                        flat_raw_vals.push(value);
                        raw_row_vals.push((value, sort_start, sort_pos, row_idx));
                    }
                    let seeds = defined.is_none()
                        && !matches!(knowledge_row.justification, Justification::FormalType);
                    row_def_raw.push(defined);
                    row_seeds_constraint.push(seeds);
                }
            } else {
                row_is_incomplete.push(true);
                has_incomplete_rows = true;
                row_def_raw.push(None);
                row_seeds_constraint.push(false);
            }
            propositions.push(proposition);
            row_prop_hashes.push(std::sync::atomic::AtomicU64::new(cached_hash));
            row_val_slices.push((start, flat_raw_vals.len() as u32));
        }

        for slot in 0..block_count {
            block_row_offsets[slot + 1] += block_row_offsets[slot];
            edge_target_offsets[slot + 1] += edge_target_offsets[slot];
        }
        let mut block_cursor = block_row_offsets[..block_count].to_vec();
        let mut block_rows = vec![
            BlockKnowledgeRow {
                position: 0,
                row_idx: 0
            };
            raw_block_rows.len()
        ];
        for (slot, row) in raw_block_rows {
            let write_index = block_cursor[slot] as usize;
            block_cursor[slot] += 1;
            block_rows[write_index] = row;
        }
        for slot in 0..block_count {
            let start = block_row_offsets[slot] as usize;
            let end = block_row_offsets[slot + 1] as usize;
            let slice = &mut block_rows[start..end];
            if slice.len() > 1 && !slice.is_sorted_by_key(|row| (row.position, row.row_idx)) {
                slice.sort_unstable_by_key(|row| (row.position, row.row_idx));
            }
        }
        let mut edge_target_rows = if raw_edge_target_rows.is_empty() {
            Vec::new()
        } else {
            let mut edge_cursor = edge_target_offsets[..block_count].to_vec();
            let mut flat = vec![0u32; raw_edge_target_rows.len()];
            for (slot, row_idx) in raw_edge_target_rows {
                let write_index = edge_cursor[slot] as usize;
                edge_cursor[slot] += 1;
                flat[write_index] = row_idx;
            }
            flat
        };
        let _ = &mut edge_target_rows;
        if exact_edge_rows.len() > 1 && !exact_edge_rows.is_sorted() {
            exact_edge_rows.sort_unstable();
        }

        let mut by_preorder = (0..block_count).collect::<Vec<_>>();
        let preorder_key = |slot: usize| {
            let block = BlockId::new(slot as u64 + 1).expect("dense block identity");
            graph
                .dominance_of(block)
                .map_or(0, |dom| dom.traversal_start())
        };
        if by_preorder.len() > 1 && !by_preorder.is_sorted_by_key(|&slot| preorder_key(slot)) {
            by_preorder.sort_unstable_by_key(|&slot| preorder_key(slot));
        }
        let mut strict_dom_block_count = vec![0usize; block_count];
        let mut strict_dom_edge_count = vec![0usize; block_count];
        for slot in by_preorder {
            let block = BlockId::new(slot as u64 + 1).expect("dense block identity");
            if let Some(parent) = graph.immediate_dominator(block)? {
                let p_slot = usize::try_from(parent.get() - 1).unwrap_or(usize::MAX);
                let p_blocks = (block_row_offsets[p_slot + 1] - block_row_offsets[p_slot]) as usize;
                let p_edges =
                    (edge_target_offsets[p_slot + 1] - edge_target_offsets[p_slot]) as usize;
                strict_dom_block_count[slot] = strict_dom_block_count[p_slot] + p_blocks;
                strict_dom_edge_count[slot] = strict_dom_edge_count[p_slot] + p_edges;
            }
        }
        let has_edge_or_cleanup_rows =
            !cleanup_rows.is_empty() || !exact_edge_rows.is_empty() || !edge_target_rows.is_empty();

        if distinct_values.len() > 1 {
            if !distinct_values.is_sorted() {
                distinct_values.sort_unstable();
            }
            distinct_values.dedup();
        }
        let max_val_slot = distinct_values
            .last()
            .and_then(|value| usize::try_from(value.get() - 1).ok())
            .unwrap_or(0);
        let mut val_dense =
            if !distinct_values.is_empty() && max_val_slot <= distinct_values.len() * 4 + 64 {
                let mut map = vec![u32::MAX; max_val_slot + 1];
                for (dense, &value) in distinct_values.iter().enumerate() {
                    map[usize::try_from(value.get() - 1).expect("bounded value id")] = dense as u32;
                }
                map
            } else {
                Vec::new()
            };
        let lookup_val = |value: ValueId| -> Option<u32> {
            if !val_dense.is_empty() {
                let slot = usize::try_from(value.get() - 1).ok()?;
                let mapped = *val_dense.get(slot)?;
                (mapped != u32::MAX).then_some(mapped)
            } else {
                distinct_values
                    .binary_search(&value)
                    .ok()
                    .map(|found_index| found_index as u32)
            }
        };

        let mut val_row_ranges = vec![(0u32, 0u32); distinct_values.len()];
        let mut counts = vec![0u32; distinct_values.len()];
        for &(value, _, _, _) in &raw_row_vals {
            if let Some(dense) = lookup_val(value) {
                counts[dense as usize] += 1;
            }
        }
        let mut offset = 0u32;
        for (dense, &count) in counts.iter().enumerate() {
            val_row_ranges[dense] = (offset, offset + count);
            offset += count;
        }
        let mut write_pos = val_row_ranges
            .iter()
            .map(|(start, _)| *start)
            .collect::<Vec<_>>();
        let mut val_rows = vec![
            ValueRowRef {
                traversal_start: 0,
                position: 0,
                row_idx: 0,
            };
            offset as usize
        ];
        for (value, traversal_start, position, row_idx) in raw_row_vals {
            if let Some(dense) = lookup_val(value) {
                let slot = write_pos[dense as usize] as usize;
                write_pos[dense as usize] += 1;
                val_rows[slot] = ValueRowRef {
                    traversal_start,
                    position,
                    row_idx,
                };
            }
        }
        for &(start, end) in &val_row_ranges {
            let slice = &mut val_rows[start as usize..end as usize];
            if slice.len() > 1
                && !slice.is_sorted_by_key(|entry| {
                    (entry.traversal_start, entry.position, entry.row_idx)
                })
            {
                slice.sort_unstable_by_key(|entry| {
                    (entry.traversal_start, entry.position, entry.row_idx)
                });
            }
        }

        let mut row_val_ranges = Vec::with_capacity(row_count);
        let mut row_vals = Vec::with_capacity(flat_raw_vals.len());
        for &(raw_start, raw_end) in &row_val_slices {
            let out_start = row_vals.len() as u32;
            for &value in &flat_raw_vals[raw_start as usize..raw_end as usize] {
                if let Some(dense) = lookup_val(value) {
                    row_vals.push(dense);
                }
            }
            row_val_ranges.push((out_start, row_vals.len() as u32));
        }

        // Build directed cone-of-influence adjacency: pure single-result definitions
        // expand backward from their result, and only expand forward from operands
        // when their result reaches a non-FormalType constraint row.
        let val_count = distinct_values.len();
        let mut row_def_dense = vec![u32::MAX; row_count];
        let mut def_counts = vec![0u32; val_count];
        let mut total_defs = 0u32;
        for (row_idx, def) in row_def_raw.into_iter().enumerate() {
            if let Some(value) = def
                && let Some(dense) = lookup_val(value)
            {
                row_def_dense[row_idx] = dense;
                def_counts[dense as usize] += 1;
                total_defs += 1;
            }
        }
        let (cone_val_row_ranges, cone_val_rows) = if total_defs == 0 {
            (val_row_ranges.clone(), val_rows.clone())
        } else {
            let has_constraint_seed = row_seeds_constraint.iter().any(|&seeds| seeds);
            let def_reaches_constraint = if has_constraint_seed {
                let mut val_def_ranges = vec![(0u32, 0u32); val_count];
                let mut def_offset = 0u32;
                for (dense, &count) in def_counts.iter().enumerate() {
                    val_def_ranges[dense] = (def_offset, def_offset + count);
                    def_offset += count;
                }
                let mut def_write = val_def_ranges
                    .iter()
                    .map(|(start, _)| *start)
                    .collect::<Vec<_>>();
                let mut val_def_rows = vec![0u32; def_offset as usize];
                for (row_idx, &def_dense) in row_def_dense.iter().enumerate() {
                    if def_dense != u32::MAX {
                        let slot = def_write[def_dense as usize] as usize;
                        def_write[def_dense as usize] += 1;
                        val_def_rows[slot] = row_idx as u32;
                    }
                }
                let mut val_constrained = vec![false; val_count];
                let mut reaches = vec![false; row_count];
                let mut constraint_work = Vec::new();
                for (row_idx, &seeds) in row_seeds_constraint.iter().enumerate() {
                    if seeds {
                        let (v_start, v_end) = row_val_ranges[row_idx];
                        for &dense in &row_vals[v_start as usize..v_end as usize] {
                            if !val_constrained[dense as usize] {
                                val_constrained[dense as usize] = true;
                                constraint_work.push(dense);
                            }
                        }
                    }
                }
                while let Some(dense) = constraint_work.pop() {
                    let (d_start, d_end) = val_def_ranges[dense as usize];
                    for &row_idx in &val_def_rows[d_start as usize..d_end as usize] {
                        let row_slot = row_idx as usize;
                        if reaches[row_slot] {
                            continue;
                        }
                        reaches[row_slot] = true;
                        let (v_start, v_end) = row_val_ranges[row_slot];
                        for &operand in &row_vals[v_start as usize..v_end as usize] {
                            if !val_constrained[operand as usize] {
                                val_constrained[operand as usize] = true;
                                constraint_work.push(operand);
                            }
                        }
                    }
                }
                reaches
            } else {
                Vec::new()
            };
            let mut cone_ranges = Vec::with_capacity(val_count);
            let mut cone_rows = Vec::with_capacity(val_rows.len());
            for (dense, &(start, end)) in val_row_ranges.iter().enumerate() {
                let cone_start = cone_rows.len() as u32;
                for &entry in &val_rows[start as usize..end as usize] {
                    let row_slot = entry.row_idx as usize;
                    let def = row_def_dense[row_slot];
                    if def == u32::MAX
                        || def == dense as u32
                        || (!def_reaches_constraint.is_empty() && def_reaches_constraint[row_slot])
                    {
                        cone_rows.push(entry);
                    }
                }
                cone_ranges.push((cone_start, cone_rows.len() as u32));
            }
            (cone_ranges, cone_rows)
        };
        let _ = &mut val_dense;

        Ok(Self {
            row_ids,
            row_facts,
            row_has_symbolic_app,
            row_points,
            row_is_axiom,
            propositions,
            row_prop_hashes,
            row_locations,
            bad_rows,
            block_row_offsets,
            block_rows,
            edge_target_offsets,
            edge_target_rows,
            exact_edge_rows,
            cleanup_rows,
            strict_dom_block_count,
            strict_dom_edge_count,
            has_edge_or_cleanup_rows,
            distinct_values,
            val_dense,
            val_row_ranges,
            val_rows,
            cone_val_row_ranges,
            cone_val_rows,
            row_val_ranges,
            row_vals,
            always_kept,
            extra_rows: Vec::new(),
            row_is_incomplete,
            has_incomplete_rows,
        })
    }

    /// The rows mentioning each value: only those that can influence it when
    /// `use_cone` is set. Appended rows are never classified for the cone, so
    /// their presence selects the full adjacency.
    pub(super) fn adjacency(&self, use_cone: bool) -> (&[(u32, u32)], &[ValueRowRef]) {
        if use_cone && self.extra_rows.is_empty() {
            (&self.cone_val_row_ranges, &self.cone_val_rows)
        } else {
            (&self.val_row_ranges, &self.val_rows)
        }
    }

    pub(super) fn block_rows_of(&self, slot: usize) -> &[BlockKnowledgeRow] {
        let start = self.block_row_offsets[slot] as usize;
        let end = self.block_row_offsets[slot + 1] as usize;
        &self.block_rows[start..end]
    }

    pub(super) fn edge_target_rows_of(&self, slot: usize) -> &[u32] {
        let start = self.edge_target_offsets[slot] as usize;
        let end = self.edge_target_offsets[slot + 1] as usize;
        &self.edge_target_rows[start..end]
    }

    #[inline]
    pub(super) fn row_values(&self, row_idx: u32) -> &[u32] {
        let (start, end) = self.row_val_ranges[row_idx as usize];
        &self.row_vals[start as usize..end as usize]
    }

    pub(super) fn lookup_val(&self, value: ValueId) -> Option<u32> {
        if !self.val_dense.is_empty() {
            let slot = usize::try_from(value.get() - 1).ok()?;
            let mapped = *self.val_dense.get(slot)?;
            (mapped != u32::MAX).then_some(mapped)
        } else {
            self.distinct_values
                .binary_search(&value)
                .ok()
                .map(|found_index| found_index as u32)
        }
    }

    pub(super) fn check_bad_rows(
        &self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
    ) -> Checked<()> {
        if self.bad_rows.is_empty() {
            return Ok(());
        }
        for &(row, available_from) in &self.bad_rows {
            if !graph.dominates(available_from, point)? {
                continue;
            }
            let proposition = knowledge_proposition(tables, row).ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "knowledge row has no proposition",
                )
            })?;
            concrete(tables, id, concerns, &proposition)?;
        }
        Ok(())
    }

    pub(super) fn dominates_row(
        &self,
        graph: &Graph,
        row_idx: usize,
        point: ProgramPoint,
        used_block: semantic_vocabulary::BlockId,
        used_pos: usize,
        used_dom: &terminal_semantics::control_graph::DominanceInterval,
    ) -> Checked<bool> {
        match self.row_locations[row_idx] {
            RowLocation::Block { block, position } => {
                if block == used_block {
                    Ok(position <= used_pos)
                } else {
                    Ok(graph.dominance_of(block)?.dominates(used_dom))
                }
            }
            // Edge rows are available at their own edge and everywhere
            // dominated by their unique entrance. Cleanup has additional
            // ordering rules on the source block.
            RowLocation::EdgeDominated { target } => match point {
                ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. } => {
                    graph.dominates(self.row_points[row_idx], point)
                }
                ProgramPoint::Edge(_)
                | ProgramPoint::BlockEntry(_)
                | ProgramPoint::AfterOperation(_) => Ok(self.row_points[row_idx] == point
                    || graph.dominance_of(target)?.dominates(used_dom)),
            },
            RowLocation::ExactEdge => Ok(self.row_points[row_idx] == point),
            RowLocation::Cleanup => graph.dominates(self.row_points[row_idx], point),
        }
    }

    pub(super) fn count_dominating(
        &self,
        graph: &Graph,
        point: ProgramPoint,
        used_block: semantic_vocabulary::BlockId,
        used_pos: usize,
        used_dom: &terminal_semantics::control_graph::DominanceInterval,
    ) -> Checked<usize> {
        let used_slot = usize::try_from(used_block.get() - 1).unwrap_or(usize::MAX);
        let mut total = self.strict_dom_block_count[used_slot]
            + self
                .block_rows_of(used_slot)
                .partition_point(|row| row.position <= used_pos);
        for &row_idx in &self.extra_rows {
            if self.dominates_row(
                graph,
                row_idx as usize,
                point,
                used_block,
                used_pos,
                used_dom,
            )? {
                total += 1;
            }
        }
        if !self.has_edge_or_cleanup_rows {
            return Ok(total);
        }
        if matches!(
            point,
            ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. }
        ) {
            let mut cursor = Some(used_block);
            while let Some(block) = cursor {
                let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
                for &row_idx in self.edge_target_rows_of(slot) {
                    if graph.dominates(self.row_points[row_idx as usize], point)? {
                        total += 1;
                    }
                }
                cursor = graph.immediate_dominator(block)?;
            }
        } else {
            // The edge's use point is the end of its source block. Count
            // inherited facts once, then add only facts local to this edge.
            total +=
                self.strict_dom_edge_count[used_slot] + self.edge_target_rows_of(used_slot).len();
            if let ProgramPoint::Edge(used_edge) = point {
                let start = self
                    .exact_edge_rows
                    .partition_point(|&(edge, _)| edge < used_edge);
                for &(edge, row_idx) in &self.exact_edge_rows[start..] {
                    if edge != used_edge {
                        break;
                    }
                    let already_counted = match self.row_locations[row_idx as usize] {
                        RowLocation::EdgeDominated { target } => {
                            graph.dominance_of(target)?.dominates(used_dom)
                        }
                        RowLocation::Block { .. }
                        | RowLocation::ExactEdge
                        | RowLocation::Cleanup => false,
                    };
                    if !already_counted {
                        total += 1;
                    }
                }
            }
        }
        for &row_idx in &self.cleanup_rows {
            if graph.dominates(self.row_points[row_idx as usize], point)? {
                total += 1;
            }
        }
        Ok(total)
    }

    pub(super) fn materialize<'a, Assumption>(
        &'a self,
        rows: &[u32],
        assumption: impl Fn(&'a Proposition) -> Assumption,
    ) -> Hypotheses<Assumption> {
        let mut axiom_count = 0usize;
        for &row_idx in rows {
            if self.row_is_axiom[row_idx as usize] {
                axiom_count += 1;
            }
        }
        let assumption_count = rows.len() - axiom_count;
        let mut assumption_rows = Vec::with_capacity(assumption_count);
        let mut axiom_rows = Vec::with_capacity(axiom_count);
        let mut assumptions = Vec::with_capacity(assumption_count);
        let mut axioms = Vec::with_capacity(axiom_count);
        for &row_idx in rows {
            let row_slot = row_idx as usize;
            let row = self.row_ids[row_slot];
            let proposition = self.propositions[row_slot]
                .as_ref()
                .expect("validated proposition");
            if self.row_is_axiom[row_slot] {
                axiom_rows.push(row);
                axioms.push(proposition.clone());
            } else {
                assumption_rows.push(row);
                assumptions.push(assumption(proposition));
            }
        }
        Hypotheses {
            assumption_rows,
            axiom_rows,
            assumptions,
            axioms,
        }
    }

    pub(super) fn materialize_borrowed(&self, rows: &[u32]) -> BorrowedHypotheses<'_> {
        self.materialize(rows, std::convert::identity)
    }
}
