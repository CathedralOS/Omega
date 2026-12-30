// Reaching-walk budget constructors, index-relation disjointness/suffix
// checks, boundary case-name lookup, and runtime-index vacancy closure.

use super::super::*;

impl<'a> Storage<'a> {
    /// Propose preservation only for a demanded indexed cell with both a
    /// header snapshot and an invocation snapshot of the same backing path.
    /// As with forwarded lengths, the join checker must prove the candidate
    /// on every incoming edge before an exit can rely on it.
    pub(crate) fn indexed_input_candidates(
        &self,
        block: BlockId,
        tables: &MachineTables,
    ) -> Checked<Vec<Proposition>> {
        let mut candidates = Vec::new();
        let concerns = Construct::Block(block);
        // A joint invariant fails if it asks to preserve every observed
        // element, including the one the loop intentionally replaces. When
        // the contract asks for specific invocation snapshots, propose only
        // those elements on that array. Every candidate still needs proof
        // on the first arrival and each backedge.
        let mut requested = Vec::new();
        for clause in &self.lowered.contract.ensures {
            clause.proposition.visit_scalar_terms(|term| {
                if let ScalarTerm::StructuralRead {
                    version: semantic_vocabulary::ContentPlaceVersion::Entry,
                    root,
                    path,
                    ..
                } = term
                    && let [semantic_vocabulary::ScalarReadProjection::Index(term)] =
                        path.as_slice()
                    && let ScalarTerm::Value { id, .. } = term.as_ref()
                {
                    requested.push((*root, *id));
                }
            });
        }
        for (leaf, current) in &self.observations[index(block.get())].at_entry {
            if let [Segment::RuntimeIndex { selector }] = leaf.segments.as_slice()
                && requested.iter().any(|(root, _)| *root == leaf.root)
                && !requested.contains(&(leaf.root, *selector))
            {
                continue;
            }
            if !leaf
                .segments
                .iter()
                .any(|step| matches!(step, Segment::RuntimeIndex { .. }))
            {
                continue;
            }
            let Some(place) = self.interned(tables, leaf, concerns)? else {
                continue;
            };
            let Some(&Some(input)) = self.boundaries.entry.get(index(place.get())) else {
                continue;
            };
            let carrier = tables
                .values
                .checked(*current, self.machine, concerns)?
                .scalar_type;
            if input != *current
                && matches!(carrier, ScalarType::Integer(_))
                && tables
                    .values
                    .checked(input, self.machine, concerns)?
                    .scalar_type
                    == carrier
            {
                candidates.push(Proposition::Equal(
                    ScalarTerm::value(*current, carrier),
                    ScalarTerm::value(input, carrier),
                ));
            }
        }
        Ok(candidates)
    }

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
        Reaching::new(self.graph.block_count(), self.boundaries.reaching_budget)
    }

    pub(in crate::storage::places) fn with_index_relations<R>(
        &self,
        action: impl FnOnce(&terminal_semantics::plain_affine::IndexRelations) -> R,
    ) -> R {
        let relations = self.index_relations.get_or_init(|| {
            terminal_semantics::plain_affine::IndexRelations::with_arrival_obligations(
                self.lowered,
                self.module,
            )
        });
        action(relations)
    }

    /// A header's snapshot is indexed by its own scalar parameters. A later
    /// contract may instead name an invocation input forwarded unchanged to
    /// that header. Match at the snapshot point, never using a fact established
    /// only after it, and keep all non-index path components exact.
    pub(in crate::storage::places) fn observed_at_header(
        &self,
        block: BlockId,
        leaf: &Lineage,
        budget: &Reaching,
    ) -> Option<ValueId> {
        let observations = &self.observations[index(block.get())];
        let exact = observations.entry_value(leaf);
        if observations.at_entry.is_empty()
            || !leaf
                .segments
                .iter()
                .any(|part| matches!(part, Segment::RuntimeIndex { .. }))
        {
            return exact;
        }
        let start = observations
            .at_entry
            .partition_point(|(path, _)| path.root < leaf.root);
        // The same leaf can be named twice, once with a local selector
        // and once with its forwarded invocation input. Use a single
        // representative for the invariant and the return obligation.
        observations.at_entry[start..]
            .iter()
            .take_while(|(path, _)| path.root == leaf.root)
            .filter_map(|(path, value)| {
                (Some(*value) == exact || self.same_indexed_snapshot(block, path, leaf, budget))
                    .then_some(*value)
            })
            .min()
    }

    /// Two spellings of one cell can use different forwarded indices. Check
    /// both evaluations at the observation point, including on loop backedges.
    pub(super) fn same_indexed_snapshot(
        &self,
        block: BlockId,
        path: &Lineage,
        leaf: &Lineage,
        budget: &Reaching,
    ) -> bool {
        use terminal_semantics::plain_affine::IndexRelation;
        if path.root != leaf.root || path.segments.len() != leaf.segments.len() {
            return false;
        }
        let Some((use_block, _)) = budget.used.and_then(|point| self.graph.locate(point).ok())
        else {
            return false;
        };
        self.with_index_relations(|relations| {
            budget.crossed_entries.with_bool_slice(|crossed| {
                for (stored, requested) in path.segments.iter().zip(&leaf.segments) {
                    for segment in [stored, requested] {
                        if let Segment::RuntimeIndex { selector } = segment
                            && !relations.same_evaluation(*selector, block, use_block, crossed)
                        {
                            return false;
                        }
                    }
                    if stored != requested {
                        let (Some(left), Some(right)) = (
                            backing_index_selector(stored),
                            backing_index_selector(requested),
                        ) else {
                            return false;
                        };
                        if relations.relation(block, left, right) != IndexRelation::Equal {
                            return false;
                        }
                    }
                }
                true
            })
        })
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
            budget.crossed_entries.with_bool_slice(|crossed| {
                for segment in &left.segments {
                    if let Segment::RuntimeIndex { selector } = segment
                        && !relations.same_evaluation(*selector, row.block, use_block, crossed)
                    {
                        return false;
                    }
                }
                for segment in &right.segments {
                    if let Segment::RuntimeIndex { selector } = segment
                        && !relations.same_evaluation(*selector, use_block, use_block, crossed)
                    {
                        return false;
                    }
                }
                for (left_segment, right_segment) in left.segments.iter().zip(&right.segments) {
                    if let (Some(s1), Some(s2)) = (
                        backing_index_selector(left_segment),
                        backing_index_selector(right_segment),
                    ) {
                        if relations.relation(use_block, s1, s2) == IndexRelation::NotEqual {
                            return true;
                        }
                    } else if left_segment != right_segment {
                        return false;
                    }
                }
                false
            })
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
            budget.crossed_entries.with_bool_slice(|crossed| {
                for segment in &written.segments {
                    if let Segment::RuntimeIndex { selector } = segment
                        && !relations.same_evaluation(*selector, row.block, use_block, crossed)
                    {
                        return false;
                    }
                }
                for segment in goal_prefix {
                    if let Segment::RuntimeIndex { selector } = segment
                        && !relations.same_evaluation(*selector, use_block, use_block, crossed)
                    {
                        return false;
                    }
                }
                for (written_segment, goal_segment) in written.segments.iter().zip(goal_prefix) {
                    if written_segment == goal_segment {
                        continue;
                    }
                    let (Some(s1), Some(s2)) = (
                        backing_index_selector(written_segment),
                        backing_index_selector(goal_segment),
                    ) else {
                        return false;
                    };
                    if relations.relation(use_block, s1, s2) != IndexRelation::Equal {
                        return false;
                    }
                }
                true
            })
        });
        matched.then(|| &goal.segments[written.segments.len()..])
    }

    pub(in crate::storage::places) fn row_covers_window_at(
        &self,
        row: &Logged,
        target: &Backing,
        by: OperationId,
        crossed: &CrossedEntries,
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
            crossed.with_bool_slice(|crossed| {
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
                for (written_segment, goal_segment) in written.segments.iter().zip(goal_prefix) {
                    if written_segment == goal_segment {
                        continue;
                    }
                    let (Some(s1), Some(s2)) = (
                        backing_index_selector(written_segment),
                        backing_index_selector(goal_segment),
                    ) else {
                        return false;
                    };
                    if relations.relation(row.block, s1, s2) != IndexRelation::Equal {
                        return false;
                    }
                }
                true
            })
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
        let mut reaching = self.budget();
        reaching.observations = Observations::Boundary;
        reaching
    }

    pub(crate) fn snapshot_budget(&self) -> Reaching {
        let mut reaching = self.budget();
        reaching.observations = Observations::All;
        reaching
    }

    pub(in crate::storage::places) fn initialization_budget(&self) -> Reaching {
        // Reads supply snapshots rather than initialize storage. Suppress
        // their observations and project away identity from the same solver.
        let mut reaching = self.budget();
        reaching.initialization = Initialization::Leaf;
        reaching
    }

    pub(in crate::storage::places) fn current_extent(
        &self,
        producer: OperationId,
        trace: &Reaching,
    ) -> Checked<bool> {
        let (owner, _) = self.graph.locate(ProgramPoint::AfterOperation(producer))?;
        Ok(!trace.crossed_entries.is_crossed(index(owner.get())))
    }
}
