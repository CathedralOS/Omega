use super::super::*;

impl<'a> Storage<'a> {
    /// The case a sum holds where it still holds what it held at a storage
    /// boundary and nothing structural says which case that is: the case its
    /// names at that boundary stand for, when stage 05 named them. The query
    /// may ask for one case's exclusion; the names answer that too, so the
    /// boundary's answer is the same for every query of this sum.
    pub(in crate::storage::places) fn named_case(
        &self,
        tables: &MachineTables,
        sum: &Lineage,
        after: Option<OperationId>,
        names: &[CaseName],
        concerns: Construct,
    ) -> Checked<Reached> {
        let Some(place) = self.interned(tables, sum, concerns)? else {
            return Ok(Reached::Unknown);
        };
        let first = names.partition_point(|name| name.place < place);
        let named = names.get(first).is_some_and(|name| name.place == place);
        Ok(if named {
            Reached::NamedCase { place, after }
        } else {
            Reached::Unknown
        })
    }

    pub(in crate::storage::places) fn budget(&self) -> Reaching {
        Reaching {
            keys: super::ReachingKeyTable::default(),
            equations: Vec::new(),
            fallbacks: Vec::new(),
            boundary: BoundaryDepth::Cycle,
            initialization: Initialization::NotAsked,
            observations: Observations::None,
            selected_payload_case: None,
            use_case_edges: true,
            remaining: self.boundaries.reaching_budget,
            partial_write_depth: 0,
            crossed_entries: vec![false; self.graph.block_count()],
            selector_entries: Vec::new(),
            used: None,
            origin_point: None,
            checking_vacancy_closure: false,
            preserve_cross_carrier_scalar_view: false,
            #[cfg(test)]
            scanned_rows: 0,
        }
    }

    pub(in crate::storage::places) fn with_index_relations<R>(
        &self,
        f: impl FnOnce(&terminal_semantics::plain_affine::IndexRelations) -> R,
    ) -> R {
        let relations = self.index_relations.get_or_init(|| {
            terminal_semantics::plain_affine::IndexRelations::with_module(
                self.lowered,
                Some(self.module),
            )
        });
        f(relations)
    }

    pub(in crate::storage::places) fn row_disjoint_from_watched(
        &self,
        row: &Logged,
        watched: &Backing,
        budget: &Reaching,
    ) -> bool {
        use terminal_semantics::plain_affine::IndexRelation;
        let Some(use_point) = budget.used else {
            return false;
        };
        let Ok((use_block, _)) = self.graph.locate(use_point) else {
            return false;
        };
        let Some((left, right)) = single_inline_regions(&row.backing, watched) else {
            return false;
        };
        if !left
            .segments
            .iter()
            .chain(&right.segments)
            .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
        {
            return false;
        }
        self.with_index_relations(|relations| {
            for segment in &left.segments {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(
                        *selector,
                        row.block,
                        use_block,
                        &budget.crossed_entries,
                    )
                {
                    return false;
                }
            }
            for segment in &right.segments {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(
                        *selector,
                        use_block,
                        use_block,
                        &budget.crossed_entries,
                    )
                {
                    return false;
                }
            }
            for (a, b) in left.segments.iter().zip(&right.segments) {
                if let (Some(s1), Some(s2)) = (backing_index_selector(a), backing_index_selector(b))
                {
                    if relations.relation(use_block, s1, s2) == IndexRelation::NotEqual {
                        return true;
                    }
                } else if a != b {
                    return false;
                }
            }
            false
        })
    }

    pub(in crate::storage::places) fn proved_index_suffix<'b>(
        &self,
        row: &Logged,
        watched: &'b Backing,
        budget: &Reaching,
    ) -> Option<&'b [Segment]> {
        use terminal_semantics::plain_affine::IndexRelation;
        let use_point = budget.used?;
        let (use_block, _) = self.graph.locate(use_point).ok()?;
        let (written, goal) = single_inline_regions(&row.backing, watched)?;
        if written.segments.len() > goal.segments.len() {
            return None;
        }
        let goal_prefix = &goal.segments[..written.segments.len()];
        if !written
            .segments
            .iter()
            .chain(goal_prefix)
            .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
        {
            return None;
        }
        let matched = self.with_index_relations(|relations| {
            for segment in &written.segments {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(
                        *selector,
                        row.block,
                        use_block,
                        &budget.crossed_entries,
                    )
                {
                    return false;
                }
            }
            for segment in goal_prefix {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(
                        *selector,
                        use_block,
                        use_block,
                        &budget.crossed_entries,
                    )
                {
                    return false;
                }
            }
            for (a, b) in written.segments.iter().zip(goal_prefix) {
                if a == b {
                    continue;
                }
                let (Some(s1), Some(s2)) = (backing_index_selector(a), backing_index_selector(b))
                else {
                    return false;
                };
                if relations.relation(use_block, s1, s2) != IndexRelation::Equal {
                    return false;
                }
            }
            true
        });
        matched.then(|| &goal.segments[written.segments.len()..])
    }

    pub(in crate::storage::places) fn row_covers_window_at(
        &self,
        row: &Logged,
        target: &Backing,
        by: OperationId,
        crossed: &[bool],
    ) -> bool {
        use terminal_semantics::plain_affine::IndexRelation;
        let Ok((target_block, _)) = self.graph.locate(ProgramPoint::AfterOperation(by)) else {
            return false;
        };
        let Some((written, goal)) = single_inline_regions(&row.backing, target) else {
            return false;
        };
        if written.segments.len() > goal.segments.len() {
            return false;
        }
        let goal_prefix = &goal.segments[..written.segments.len()];
        if !written
            .segments
            .iter()
            .chain(goal_prefix)
            .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
        {
            return false;
        }
        self.with_index_relations(|relations| {
            for segment in goal_prefix {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(*selector, target_block, row.block, crossed)
                {
                    return false;
                }
            }
            for segment in &written.segments {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(*selector, row.block, row.block, crossed)
                {
                    return false;
                }
            }
            for (a, b) in written.segments.iter().zip(goal_prefix) {
                if a == b {
                    continue;
                }
                let (Some(s1), Some(s2)) = (backing_index_selector(a), backing_index_selector(b))
                else {
                    return false;
                };
                if relations.relation(row.block, s1, s2) != IndexRelation::Equal {
                    return false;
                }
            }
            true
        })
    }

    pub(in crate::storage::places) fn vacancy_closed_before_use(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        row: &Logged,
        budget: &Reaching,
        concerns: Construct,
    ) -> Checked<bool> {
        if budget.checking_vacancy_closure {
            return Ok(false);
        }
        let Some((use_block, use_up_to)) = budget.origin_point else {
            return Ok(false);
        };
        if !row.backing.has_runtime_index() {
            return Ok(false);
        }
        let mut sub = self.budget();
        sub.checking_vacancy_closure = true;
        sub.used = budget.used;
        sub.origin_point = budget.origin_point;
        Ok(self.reaching(
            references,
            tables,
            Asked::Window {
                backing: &row.backing,
                by: row.operation,
                restored: &[],
                established_uses: &[],
            },
            (use_block, use_up_to),
            &mut sub,
            concerns,
        )? == Reached::Closed)
    }

    pub(in crate::storage::places) fn provenance_budget(&self) -> Reaching {
        Reaching {
            observations: Observations::Boundary,
            ..self.budget()
        }
    }

    pub(crate) fn snapshot_budget(&self) -> Reaching {
        Reaching {
            observations: Observations::All,
            ..self.budget()
        }
    }

    pub(in crate::storage::places) fn initialization_budget(&self) -> Reaching {
        // Reads supply snapshots rather than initialize storage. Suppress
        // their observations and project away identity from the same solver.
        Reaching {
            initialization: Initialization::Leaf,
            ..self.budget()
        }
    }

    pub(in crate::storage::places) fn current_extent(
        &self,
        producer: OperationId,
        trace: &Reaching,
    ) -> Checked<bool> {
        let (owner, _) = self.graph.locate(ProgramPoint::AfterOperation(producer))?;
        Ok(!trace.crossed_entries[index(owner.get())])
    }
}
