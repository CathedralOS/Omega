// SharedKnowledgeIndex construction, dominance counts, and hypothesis materialization.

use super::*;

impl SharedKnowledgeIndex {
    /// Computes and caches a nonzero hash for `row_id`'s proposition on first use.
    #[inline]
    pub(crate) fn row_prop_hash(&self, row_id: KnowledgeId, proposition: &Proposition) -> u64 {
        use std::hash::BuildHasher;
        if let Ok(row_slot) = usize::try_from(row_id.get() - 1)
            && let Some(row) = self.rows.get(row_slot)
            && row.id == row_id
        {
            let cached = row.prop_hash.load(std::sync::atomic::Ordering::Relaxed);
            if cached != 0 {
                return cached;
            }
            let hash = arena::BuildIndexHasher.hash_one(proposition) | 1;
            row.prop_hash
                .store(hash, std::sync::atomic::Ordering::Relaxed);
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
        let mut trail = previous
            .as_mut()
            .map(|prior| std::mem::take(&mut prior.trail))
            .unwrap_or_default();
        trail.reset(block_count);
        let mut expanded = previous
            .as_mut()
            .map(|prior| std::mem::take(&mut prior.expanded))
            .unwrap_or_default();
        if !reuse_same_machine_propositions {
            expanded.pages.clear();
        }
        let dom_tree_csr = if reuse_same_machine_propositions
            && let Some(prior_csr) = previous
                .as_mut()
                .and_then(|prior| prior.dom_tree_csr.take())
            && prior_csr.offsets.len() == block_count + 1
        {
            let lock = std::sync::OnceLock::new();
            let _ = lock.set(prior_csr);
            lock
        } else {
            std::sync::OnceLock::new()
        };
        // Only the same machine can reuse proposition hashes. Refill the row
        // buffer in order, releasing the previous graph and value indices
        // before building the next ones.
        let mut rows = previous.map(|prior| prior.rows).unwrap_or_default();
        if reuse_same_machine_propositions {
            rows.truncate(row_count);
        } else {
            rows.clear();
        }
        rows.reserve(row_count - rows.len());
        let mut bad_rows = Vec::new();
        let mut block_row_offsets = vec![0u32; block_count + 1];
        let mut raw_block_rows: Vec<(usize, BlockKnowledgeRow)> = Vec::with_capacity(row_count);
        let mut edge_target_offsets = vec![0u32; block_count + 1];
        let mut raw_edge_target_rows: Vec<(usize, u32)> = Vec::new();
        let mut exact_edge_rows = Vec::new();
        let mut cleanup_rows = Vec::new();
        let mut always_kept = Vec::new();
        let mut row_inputs = Vec::with_capacity(row_count);
        let mut distinct_values = Vec::new();
        let mut distinct_cases = Vec::new();
        let mut row_def_raw: Vec<Option<ValueId>> = Vec::with_capacity(row_count);
        let mut row_seeds_constraint: Vec<bool> = Vec::with_capacity(row_count);
        let mut has_incomplete_rows = false;

        for (row_pos, (row, knowledge_row)) in tables.knowledge.iter().enumerate() {
            let row_idx = u32::try_from(row_pos).unwrap_or(u32::MAX);
            let inputs = tables
                .propositions
                .dependency_inputs(knowledge_row.proposition)
                .filter(|(values, _, _)| {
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
            let fact = knowledge_row.proposition;
            let features = tables.propositions.features(fact);
            if features.is_some() {
                expanded.include(fact);
            }
            let has_symbolic_app = features.is_some_and(|summary| summary.symbolic_application);
            let cached_hash = rows
                .get(row_pos)
                .filter(|row| row.fact == fact)
                .map_or(0, |row| {
                    row.prop_hash.load(std::sync::atomic::Ordering::Relaxed)
                });
            let row_values = inputs.map_or(&[][..], |(values, _, _)| values);
            let row_cases_slice = inputs.map_or(&[][..], |(_, cases, _)| cases);
            let (is_axiom, defined) = definition(tables, knowledge_row, row_values);
            let defined = defined.or_else(|| join_definition(graph, tables, knowledge_row));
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
            // Borrow the arena's input slices and store the dominance key once
            // per row. A join predicate can mention many values and sum cases.
            distinct_values.extend_from_slice(row_values);
            distinct_cases.extend_from_slice(row_cases_slice);
            row_inputs.push((row_values, row_cases_slice, sort_start, sort_pos));
            let is_incomplete = if let Some((values, cases, raw_complete)) = inputs {
                let complete = raw_complete && !has_symbolic_app;
                if !complete {
                    has_incomplete_rows = true;
                }
                if !complete || (values.is_empty() && cases.is_empty()) {
                    always_kept.push(row_idx);
                    row_def_raw.push(None);
                    row_seeds_constraint.push(false);
                } else {
                    let seeds = defined.is_none()
                        && !matches!(knowledge_row.justification, Justification::FormalType);
                    row_def_raw.push(defined);
                    row_seeds_constraint.push(seeds);
                }
                !complete
            } else {
                has_incomplete_rows = true;
                row_def_raw.push(None);
                row_seeds_constraint.push(false);
                true
            };
            let mut flags = 0u8;
            if features.is_some_and(|summary| summary.cpu_supports) {
                flags |= ROW_FLAG_CPU_SUPPORTS;
            }
            if is_axiom {
                flags |= ROW_FLAG_IS_AXIOM;
            }
            if is_incomplete {
                flags |= ROW_FLAG_IS_INCOMPLETE;
            }
            let indexed = IndexedRow {
                defined: u32::MAX,
                next_in_block: u32::MAX,
                id: row,
                fact: knowledge_row.proposition,
                available_from: knowledge_row.available_from,
                location,
                val_range: (0, 0),
                case_range: (0, 0),
                flags,
                prop_hash: std::sync::atomic::AtomicU64::new(cached_hash),
            };
            if let Some(prior) = rows.get_mut(row_pos) {
                *prior = indexed;
            } else {
                rows.push(indexed);
            }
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
        let edge_target_rows = if raw_edge_target_rows.is_empty() {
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
        let mut blocks: Vec<IndexedBlock> = (0..block_count)
            .map(|slot| IndexedBlock {
                first_extra: u32::MAX,
                last_extra: u32::MAX,
                block_rows: (block_row_offsets[slot], block_row_offsets[slot + 1]),
                edge_target_rows: (edge_target_offsets[slot], edge_target_offsets[slot + 1]),
                strict_dom_block_count: 0,
                strict_dom_edge_count: 0,
            })
            .collect();
        for slot in by_preorder {
            let block = BlockId::new(slot as u64 + 1).expect("dense block identity");
            let parent = graph.immediate_dominator(block)?;
            let info = blocks[slot];
            trail.record(
                slot,
                parent.map(|block| (block.get() - 1) as usize),
                info.block_rows.0 != info.block_rows.1
                    || info.edge_target_rows.0 != info.edge_target_rows.1,
            );
            if let Some(parent) = parent {
                let p_slot = usize::try_from(parent.get() - 1).unwrap_or(usize::MAX);
                let p_block = blocks[p_slot];
                let p_blocks = (p_block.block_rows.1 - p_block.block_rows.0) as usize;
                let p_edges = (p_block.edge_target_rows.1 - p_block.edge_target_rows.0) as usize;
                blocks[slot].strict_dom_block_count = p_block.strict_dom_block_count + p_blocks;
                blocks[slot].strict_dom_edge_count = p_block.strict_dom_edge_count + p_edges;
            }
        }
        let has_edge_or_cleanup_rows =
            !cleanup_rows.is_empty() || !exact_edge_rows.is_empty() || !edge_target_rows.is_empty();

        let input_count = distinct_values.len();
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
        let val_dense =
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

        let val_count = distinct_values.len();
        let case_input_count = distinct_cases.len();
        if distinct_cases.len() > 1 {
            if !distinct_cases.is_sorted() {
                distinct_cases.sort_unstable();
            }
            distinct_cases.dedup();
        }
        let max_case_slot = distinct_cases
            .last()
            .and_then(|subject_row| usize::try_from(*subject_row).ok())
            .unwrap_or(0);
        let case_dense =
            if !distinct_cases.is_empty() && max_case_slot <= distinct_cases.len() * 4 + 64 {
                let mut map = vec![u32::MAX; max_case_slot + 1];
                for (dense, &subject_row) in distinct_cases.iter().enumerate() {
                    map[subject_row as usize] = dense as u32;
                }
                map
            } else {
                Vec::new()
            };
        let lookup_case = |subject_row: u32| -> Option<u32> {
            if !case_dense.is_empty() {
                let mapped = *case_dense.get(subject_row as usize)?;
                (mapped != u32::MAX).then_some(mapped)
            } else {
                distinct_cases
                    .binary_search(&subject_row)
                    .ok()
                    .map(|found_index| found_index as u32)
            }
        };
        let case_count = distinct_cases.len();

        // Resolve each mention once. Incomplete rows keep their value and case
        // ranges for narrowing, but never become direct adjacency entries.
        let mut row_vals = Vec::with_capacity(input_count);
        let mut write_pos = vec![0u32; val_count];
        let mut row_cases = Vec::with_capacity(case_input_count);
        let mut case_write_pos = vec![0u32; case_count];
        for (row, &(val_inputs, case_inputs, _, _)) in rows.iter_mut().zip(&row_inputs) {
            let val_start = row_vals.len() as u32;
            for &value in val_inputs {
                if let Some(dense) = lookup_val(value) {
                    row_vals.push(dense);
                    if !row.is_incomplete() {
                        write_pos[dense as usize] += 1;
                    }
                }
            }
            row.val_range = (val_start, row_vals.len() as u32);
            let case_start = row_cases.len() as u32;
            for &subject_row in case_inputs {
                if let Some(dense_case) = lookup_case(subject_row) {
                    row_cases.push(dense_case);
                    if !row.is_incomplete() {
                        case_write_pos[dense_case as usize] += 1;
                    }
                }
            }
            row.case_range = (case_start, row_cases.len() as u32);
        }
        let mut values = Vec::with_capacity(val_count);
        let mut offset = 0u32;
        for (&id, position) in distinct_values.iter().zip(&mut write_pos) {
            let count = std::mem::replace(position, offset);
            let range = (offset, offset + count);
            values.push(IndexedValue {
                constrained: false,
                extra: arena::Handle::invalid(),
                id,
                direct_rows: range,
                cone_rows: range,
            });
            offset += count;
        }
        let mut val_rows = vec![
            ValueRowRef {
                traversal_start: 0,
                position: 0,
                row_idx: 0,
            };
            offset as usize
        ];
        let mut case_subjects = Vec::with_capacity(case_count);
        let mut case_offset = 0u32;
        for (&subject_row, position) in distinct_cases.iter().zip(&mut case_write_pos) {
            let count = std::mem::replace(position, case_offset);
            let range = (case_offset, case_offset + count);
            case_subjects.push(IndexedCaseSubject {
                extra: arena::Handle::invalid(),
                subject_row,
                direct_rows: range,
            });
            case_offset += count;
        }
        let mut case_rows = vec![
            ValueRowRef {
                traversal_start: 0,
                position: 0,
                row_idx: 0,
            };
            case_offset as usize
        ];
        for (row_pos, (row, (_, _, traversal_start, position))) in
            rows.iter().zip(row_inputs).enumerate()
        {
            if row.is_incomplete() {
                continue;
            }
            let entry = ValueRowRef {
                traversal_start,
                position,
                row_idx: u32::try_from(row_pos).unwrap_or(u32::MAX),
            };
            let (start, end) = row.val_range;
            for &dense in &row_vals[start as usize..end as usize] {
                let slot = &mut write_pos[dense as usize];
                val_rows[*slot as usize] = entry;
                *slot += 1;
            }
            let (case_start, case_end) = row.case_range;
            for &dense_case in &row_cases[case_start as usize..case_end as usize] {
                let slot = &mut case_write_pos[dense_case as usize];
                case_rows[*slot as usize] = entry;
                *slot += 1;
            }
        }
        drop(write_pos);
        drop(case_write_pos);
        drop(distinct_cases);
        for entry in &values {
            let (start, end) = entry.direct_rows;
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
        for entry in &case_subjects {
            let (start, end) = entry.direct_rows;
            let slice = &mut case_rows[start as usize..end as usize];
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

        // Build directed cone-of-influence adjacency: pure single-result definitions
        // expand backward from their result, and only expand forward from operands
        // when their result reaches a non-FormalType constraint row.
        let mut has_definitions = false;
        for (row, definition) in rows.iter_mut().zip(row_def_raw) {
            if let Some(dense) = definition.and_then(lookup_val) {
                row.defined = dense;
                has_definitions = true;
            }
        }
        drop(distinct_values);
        let mut pending = Vec::new();
        for (row, seeds) in rows.iter().zip(row_seeds_constraint) {
            if seeds {
                let (start, end) = row.val_range;
                pending.extend_from_slice(&row_vals[start as usize..end as usize]);
            }
        }
        let mut links = arena::Arena::new();
        Self::propagate_constraints(
            &mut values,
            &rows,
            &row_vals,
            &val_rows,
            &mut links,
            pending,
            false,
        );
        let (has_cone_rows, cone_val_rows) = if !has_definitions {
            (false, Vec::new())
        } else {
            let constrained = values
                .iter()
                .map(|value| value.constrained)
                .collect::<Vec<_>>();
            let mut cone_rows = Vec::with_capacity(val_rows.len());
            for (dense, value_entry) in values.iter_mut().enumerate() {
                let (start, end) = value_entry.direct_rows;
                let cone_start = cone_rows.len() as u32;
                for &entry in &val_rows[start as usize..end as usize] {
                    let row_slot = entry.row_idx as usize;
                    let def = rows[row_slot].defined;
                    if def == u32::MAX || def == dense as u32 || constrained[def as usize] {
                        cone_rows.push(entry);
                    }
                }
                value_entry.cone_rows = (cone_start, cone_rows.len() as u32);
            }
            (true, cone_rows)
        };

        Ok(Self {
            rows,
            trail,
            dom_tree_csr,
            expanded,
            bad_rows,
            blocks,
            block_rows,
            edge_target_rows,
            exact_edge_rows,
            cleanup_rows,
            has_edge_or_cleanup_rows,
            values,
            val_dense,
            val_rows,
            cone_val_rows,
            has_cone_rows,
            row_vals,
            case_subjects,
            case_dense,
            case_rows,
            row_cases,
            always_kept,
            extra_rows: Vec::new(),
            links,
            has_incomplete_rows,
        })
    }

    pub(in crate::discharge) fn block_entry_extra_rows_of(
        &self,
        slot: usize,
    ) -> impl Iterator<Item = u32> + '_ {
        let mut row = self.blocks[slot].first_extra;
        std::iter::from_fn(move || {
            if row == u32::MAX {
                return None;
            }
            let current = row;
            row = self.rows[current as usize].next_in_block;
            Some(current)
        })
    }

    pub(super) fn linked_rows(
        &self,
        mut head: arena::Handle<RowLink>,
    ) -> impl Iterator<Item = u32> + '_ {
        std::iter::from_fn(move || {
            if !head.is_valid() {
                return None;
            }
            let link = self.links.get(head);
            head = link.next;
            Some(link.row)
        })
    }

    // A new constraint can make an older definition relevant from its operands.
    // Add the missing reverse edges to the overlay without rebuilding the CSR.
    pub(super) fn propagate_constraints(
        values: &mut [IndexedValue],
        rows: &[IndexedRow],
        row_vals: &[u32],
        val_rows: &[ValueRowRef],
        links: &mut arena::Arena<RowLink>,
        mut pending: Vec<u32>,
        incremental: bool,
    ) {
        while let Some(value) = pending.pop() {
            let indexed = &mut values[value as usize];
            if std::mem::replace(&mut indexed.constrained, true) {
                continue;
            }
            let (start, end) = indexed.direct_rows;
            let mut head = indexed.extra;
            while head.is_valid() {
                let link = links.get(head);
                head = link.next;
                let row = &rows[link.row as usize];
                if row.defined == value {
                    pending.extend_from_slice(
                        &row_vals[row.val_range.0 as usize..row.val_range.1 as usize],
                    );
                }
            }
            for entry in &val_rows[start as usize..end as usize] {
                let row = &rows[entry.row_idx as usize];
                if row.defined != value {
                    continue;
                }
                for &operand in &row_vals[row.val_range.0 as usize..row.val_range.1 as usize] {
                    if operand != value {
                        pending.push(operand);
                        if incremental {
                            let head = &mut values[operand as usize].extra;
                            *head = links.append(RowLink {
                                row: entry.row_idx,
                                next: *head,
                            });
                        }
                    }
                }
            }
        }
    }

    pub(super) fn adjacency(&self, use_cone: bool) -> (bool, &[ValueRowRef]) {
        if use_cone && self.has_cone_rows {
            (true, &self.cone_val_rows)
        } else {
            (use_cone, &self.val_rows)
        }
    }

    pub(in crate::discharge) fn block_slot(block: BlockId) -> usize {
        (block.get() - 1) as usize
    }

    pub(in crate::discharge) fn dom_tree_csr(&self, graph: &Graph) -> Checked<&DominatorTreeCsr> {
        if let Some(cached) = self.dom_tree_csr.get() {
            return Ok(cached);
        }
        let count = graph.block_count();
        let mut offsets = vec![0u32; count + 1];
        let mut parents = Vec::with_capacity(count);
        let mut roots = Vec::new();
        for block in 0..count {
            let parent = graph
                .immediate_dominator(BlockId::new(block as u64 + 1).expect("dense block"))?
                .map(Self::block_slot);
            if let Some(parent) = parent {
                offsets[parent + 1] += 1;
            } else {
                roots.push(block as u32);
            }
            parents.push(parent);
        }
        for block in 0..count {
            offsets[block + 1] += offsets[block];
        }
        let mut children = vec![0u32; offsets[count] as usize];
        let mut cursor = offsets.clone();
        for (block, parent) in parents.into_iter().enumerate() {
            if let Some(parent) = parent {
                let write_index = cursor[parent] as usize;
                children[write_index] = block as u32;
                cursor[parent] += 1;
            }
        }
        let built = DominatorTreeCsr {
            offsets: offsets.into_boxed_slice(),
            children: children.into_boxed_slice(),
            roots: roots.into_boxed_slice(),
        };
        let _ = self.dom_tree_csr.set(built);
        Ok(self.dom_tree_csr.get().expect("initialized dom tree csr"))
    }
    pub(in crate::discharge) fn exact_edge_rows_of(
        &self,
        edge: semantic_vocabulary::EdgeId,
    ) -> impl Iterator<Item = u32> + '_ {
        let rows = &self.exact_edge_rows;
        rows[rows.partition_point(|row| row.0 < edge)..]
            .iter()
            .take_while(move |row| row.0 == edge)
            .map(|row| row.1)
    }
    pub(in crate::discharge) fn row_fact(&self, index: u32) -> terminal_check_tables::PropId {
        self.rows[index as usize].fact
    }
    pub(in crate::discharge) fn row_available_from(&self, index: u32) -> ProgramPoint {
        self.rows[index as usize].available_from
    }
    pub(in crate::discharge) fn row_is_axiom(&self, index: u32) -> bool {
        self.rows[index as usize].is_axiom()
    }
    pub(in crate::discharge) fn block_rows_of(&self, slot: usize) -> &[BlockKnowledgeRow] {
        let (start, end) = self.blocks[slot].block_rows;
        &self.block_rows[start as usize..end as usize]
    }

    pub(in crate::discharge) fn edge_target_rows_of(&self, slot: usize) -> &[u32] {
        let (start, end) = self.blocks[slot].edge_target_rows;
        &self.edge_target_rows[start as usize..end as usize]
    }

    #[inline]
    pub(super) fn row_values(&self, row_index: u32) -> &[u32] {
        let (start, end) = self.rows[row_index as usize].val_range;
        &self.row_vals[start as usize..end as usize]
    }

    #[inline]
    pub(super) fn row_cases(&self, row_index: u32) -> &[u32] {
        let (start, end) = self.rows[row_index as usize].case_range;
        &self.row_cases[start as usize..end as usize]
    }

    pub(super) fn lookup_val(&self, value: ValueId) -> Option<u32> {
        if !self.val_dense.is_empty() {
            let slot = usize::try_from(value.get() - 1).ok()?;
            let mapped = *self.val_dense.get(slot)?;
            (mapped != u32::MAX).then_some(mapped)
        } else {
            self.values
                .binary_search_by_key(&value, |entry| entry.id)
                .ok()
                .map(|found_index| found_index as u32)
        }
    }

    pub(super) fn lookup_case(&self, subject_row: u32) -> Option<u32> {
        if !self.case_dense.is_empty() {
            let mapped = *self.case_dense.get(subject_row as usize)?;
            (mapped != u32::MAX).then_some(mapped)
        } else {
            self.case_subjects
                .binary_search_by_key(&subject_row, |entry| entry.subject_row)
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
        row_index: usize,
        point: ProgramPoint,
        used_block: semantic_vocabulary::BlockId,
        used_pos: usize,
        used_dom: &terminal_semantics::control_graph::DominanceInterval,
    ) -> Checked<bool> {
        let row = &self.rows[row_index];
        match row.location {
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
            RowLocation::EdgeDominated { target } => {
                match point {
                    ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. } => {
                        graph.dominates(row.available_from, point)
                    }
                    ProgramPoint::Edge(_)
                    | ProgramPoint::BlockEntry(_)
                    | ProgramPoint::AfterOperation(_) => Ok(row.available_from == point
                        || graph.dominance_of(target)?.dominates(used_dom)),
                }
            }
            RowLocation::ExactEdge => Ok(row.available_from == point),
            RowLocation::Cleanup => graph.dominates(row.available_from, point),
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
        let used_block_info = self.blocks[used_slot];
        let mut total = used_block_info.strict_dom_block_count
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
            for slot in self.trail.path(used_slot) {
                for &row_idx in self.edge_target_rows_of(slot) {
                    if graph.dominates(self.rows[row_idx as usize].available_from, point)? {
                        total += 1;
                    }
                }
            }
        } else {
            // The edge's use point is the end of its source block. Count
            // inherited facts once, then add only facts local to this edge.
            total +=
                used_block_info.strict_dom_edge_count + self.edge_target_rows_of(used_slot).len();
            if let ProgramPoint::Edge(used_edge) = point {
                let start = self
                    .exact_edge_rows
                    .partition_point(|&(edge, _)| edge < used_edge);
                for &(edge, row_idx) in &self.exact_edge_rows[start..] {
                    if edge != used_edge {
                        break;
                    }
                    let already_counted = match self.rows[row_idx as usize].location {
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
            if graph.dominates(self.rows[row_idx as usize].available_from, point)? {
                total += 1;
            }
        }
        Ok(total)
    }

    pub(super) fn materialize<'a, Assumption, Axiom>(
        &'a self,
        tables: &MachineTables,
        rows: &[u32],
        assumption: impl Fn(&'a Proposition) -> Assumption,
        axiom: impl Fn(&'a Proposition) -> Axiom,
    ) -> Hypotheses<Assumption, Axiom> {
        let mut axiom_count = 0usize;
        for &row_idx in rows {
            if self.rows[row_idx as usize].is_axiom() {
                axiom_count += 1;
            }
        }
        let assumption_count = rows.len() - axiom_count;
        let mut assumption_rows = Vec::with_capacity(assumption_count);
        let mut axiom_rows = Vec::with_capacity(axiom_count);
        let mut assumptions = Vec::with_capacity(assumption_count);
        let mut axioms = Vec::with_capacity(axiom_count);
        for &row_idx in rows {
            let entry = &self.rows[row_idx as usize];
            let proposition = self.expanded.resolve(tables, entry.fact);
            if entry.is_axiom() {
                axiom_rows.push(entry.id);
                axioms.push(axiom(proposition));
            } else {
                assumption_rows.push(entry.id);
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

    pub(super) fn materialize_borrowed(
        &self,
        tables: &MachineTables,
        rows: &[u32],
    ) -> BorrowedHypotheses<'_> {
        self.materialize(tables, rows, std::convert::identity, std::convert::identity)
    }
}
