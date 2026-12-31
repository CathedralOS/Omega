// Enumerates storage touches, verifies initialization and case-payload uses, coalesces nested windows, and computes domain-window consumption points.

use super::super::*;

impl<'a> Storage<'a> {
    /// Every operation and terminator that reads storage or names a case
    /// payload, in block and operation order, a block's terminator last. A
    /// refusal concerns the module (an identity that does not resolve,
    /// storage outside this route).
    pub(in crate::storage::places) fn touches(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        include_relied: bool,
    ) -> Checked<Vec<Touch<'a>>> {
        let mut op_has_invocation = Vec::new();
        if !tables.invocations.is_empty() {
            op_has_invocation.resize(self.graph.operation_count(), false);
            for invocation in tables.invocations.values() {
                if let InvocationSite::Operation(operation_id) = invocation.site {
                    let slot = index(operation_id.get());
                    if slot < op_has_invocation.len() {
                        op_has_invocation[slot] = true;
                    }
                }
            }
        }
        let mut touches = Vec::new();
        for block in &self.lowered.blocks {
            for (position, operation) in block.operations.iter().enumerate() {
                let used = self.operation_uses(operation)?;
                let mut named = used.clone();
                named.extend(self.field_destination(operation)?);
                // A store reads nothing, so it is a use only when its
                // destination lies in a case payload.
                let judged = !used.is_empty()
                    || named.iter().any(|place| {
                        place
                            .segments
                            .iter()
                            .any(|segment| matches!(segment, Segment::Case(_)))
                    });
                let releases = op_has_invocation
                    .get(index(operation.id.get()))
                    .copied()
                    .unwrap_or(false);
                if !judged && !releases {
                    continue;
                }
                let mut relied = Vec::new();
                let how = if let Some(leaf) = self.read_leaf(operation)? {
                    if include_relied
                        && !self
                            .read_premises(references, tables, operation)?
                            .is_empty()
                    {
                        relied.push(leaf);
                    }
                    Touching::Leaf
                } else if matches!(
                    operation.kind,
                    OperationKind::StructuralCaseMembership { .. }
                ) {
                    Touching::Membership
                } else {
                    Touching::Whole
                };
                touches.push(Touch {
                    cleanup: None,
                    at: Construct::Operation(operation.id),
                    block: block.id,
                    up_to: position,
                    used,
                    named,
                    relied,
                    how,
                    judged,
                    releases,
                });
            }
            for (edge, actions) in block.terminator.cleanup_rosters() {
                for (ordinal, action) in actions.iter().enumerate() {
                    use terminal_psi::TerminalAffineCleanupAction as Action;
                    let is_call = matches!(action, Action::InvokeOwned(_));
                    if !is_call && tables.mutable_omission_constructions.is_empty() {
                        continue;
                    }
                    let at = Construct::Edge(edge);
                    let used = vec![self.stored_at(action.place(), action.path(), at)?];
                    touches.push(Touch {
                        cleanup: Some((edge, crate::position(ordinal, self.machine)?)),
                        at,
                        block: block.id,
                        up_to: block.operations.len(),
                        named: used.clone(),
                        used,
                        relied: Vec::new(),
                        how: if is_call {
                            Touching::Whole
                        } else {
                            Touching::Retirement
                        },
                        judged: is_call,
                        releases: is_call,
                    });
                }
            }
            for (edge, arguments) in block.terminator.successor_storage_transfers() {
                if arguments.is_empty() {
                    continue;
                }
                let at = Construct::Edge(edge);
                let used = arguments
                    .iter()
                    .map(|argument| self.argument(argument, at))
                    .collect::<Checked<Vec<_>>>()?;
                touches.push(Touch {
                    cleanup: None,
                    at,
                    block: block.id,
                    up_to: usize::MAX,
                    named: used.clone(),
                    used,
                    relied: Vec::new(),
                    how: Touching::Whole,
                    judged: true,
                    releases: false,
                });
            }
            let (edge, used) = match &block.terminator {
                Terminator::EliminateEmpty { edge, source, path } => {
                    let at = Construct::Edge(*edge);
                    let subject = vec![self.observed(*source, path, at)?];
                    touches.push(Touch {
                        cleanup: None,
                        at,
                        block: block.id,
                        up_to: usize::MAX,
                        named: subject.clone(),
                        used: subject,
                        relied: Vec::new(),
                        how: Touching::Empty {
                            source: *source,
                            path,
                        },
                        judged: true,
                        releases: false,
                    });
                    continue;
                }
                // A dispatch reads its subject, and its roster is judged
                // with it. It has one edge per case, so it is named by its
                // block.
                Terminator::StructuralCase {
                    source,
                    path,
                    cases,
                } => {
                    let at = Construct::Block(block.id);
                    let subject = vec![self.observed(*source, path, at)?];
                    let mut used = subject.clone();
                    used.extend(
                        self.bound_payloads(block)?
                            .into_iter()
                            .map(|bound| bound.leaf),
                    );
                    let mut relied = Vec::new();
                    if include_relied {
                        for (_, leaf, _) in self.payload_premises(references, tables, block)? {
                            if !relied.contains(&leaf) {
                                relied.push(leaf);
                            }
                        }
                    }
                    touches.push(Touch {
                        cleanup: None,
                        at,
                        block: block.id,
                        up_to: usize::MAX,
                        named: subject,
                        used,
                        relied,
                        how: Touching::Dispatch(cases),
                        judged: true,
                        releases: false,
                    });
                    continue;
                }
                Terminator::ReturnStructural { edge, source, .. } => (
                    *edge,
                    vec![Lineage {
                        root: *source,
                        segments: Vec::new(),
                    }],
                ),
                Terminator::InvokeNoNormal {
                    edge,
                    structural_arguments,
                    ..
                } => (
                    *edge,
                    structural_arguments
                        .iter()
                        .map(|argument| self.argument(argument, Construct::Edge(*edge)))
                        .collect::<Checked<Vec<_>>>()?,
                ),
                // An external completion reads its arguments like any
                // transfer and, like a crash, consumes nothing: process
                // exit "may abandon outstanding in-domain obligations,
                // including linear obligations, without cleanup or
                // discharge claims" (process_exit.md, "Abandonment and
                // survivors"), so no window has to be closed before it.
                Terminator::ExternalCompletion {
                    edge,
                    structural_arguments,
                    ..
                } => (
                    *edge,
                    structural_arguments
                        .iter()
                        .map(|argument| self.argument(argument, Construct::Edge(*edge)))
                        .collect::<Checked<Vec<_>>>()?,
                ),
                Terminator::Jump { .. } | Terminator::Conditional { .. } => continue,
                Terminator::Return { edge, .. } | Terminator::ReturnUnit { edge, .. } => {
                    (*edge, Vec::new())
                }
                Terminator::PrivilegeExit {
                    edge,
                    restored_registers,
                    ..
                } => (
                    *edge,
                    restored_registers
                        .iter()
                        .map(|argument| self.argument(argument, Construct::Edge(*edge)))
                        .collect::<Checked<Vec<_>>>()?,
                ),
                // A crash may abandon an open window (dependent_values.md:
                // "A crash may abandon an open window but supplies no
                // survivor-safety theorem"): it consumes nothing.
                Terminator::Crash { .. } => continue,
            };
            // A return or a terminal transfer ends the scope of every place
            // of this machine; a jump stays inside it.
            let releases = matches!(
                block.terminator,
                Terminator::Return { .. }
                    | Terminator::ReturnUnit { .. }
                    | Terminator::ReturnStructural { .. }
                    | Terminator::InvokeNoNormal { .. }
                    | Terminator::PrivilegeExit { .. }
            );
            let judged = !used.is_empty();
            if !judged && !releases {
                continue;
            }
            touches.push(Touch {
                cleanup: None,
                at: Construct::Edge(edge),
                block: block.id,
                up_to: usize::MAX,
                named: used.clone(),
                used,
                relied: Vec::new(),
                how: Touching::Whole,
                judged,
                releases,
            });
        }
        let runtime_touches = touches.len();
        for &(block, home) in &tables.omission_scope_exits {
            let block = self.block(block)?;
            let Terminator::Jump {
                edge,
                ref cleanup_actions,
                ..
            } = block.terminator
            else {
                return Err(self.foreign(
                    Construct::Block(block.id),
                    "a lexical scope exit has no normal jump",
                ));
            };
            if cleanup_actions
                .iter()
                .any(|action| action.place() == home && action.path().is_empty())
            {
                continue;
            }
            let at = Construct::Edge(edge);
            let used = vec![self.stored_at(home, &[], at)?];
            touches.push(Touch {
                cleanup: None,
                at,
                block: block.id,
                up_to: usize::MAX,
                named: used.clone(),
                used,
                relied: Vec::new(),
                how: Touching::Retirement,
                judged: false,
                releases: false,
            });
        }
        if touches.len() != runtime_touches
            && touches.len() > 1
            && !touches.is_sorted_by_key(|touch| (touch.block, touch.up_to))
        {
            // The diagnostic names the first consumption. A proof-only block
            // exit therefore precedes the return in the later join block.
            touches.sort_by_key(|touch| (touch.block, touch.up_to));
        }
        Ok(touches)
    }

    /// One verdict per operation and terminator that reads storage or names
    /// a case payload. A refusal returned outright concerns the module (an
    /// identity that does not resolve, storage outside this route); a use
    /// that is not established is that use's verdict. A use whose payload
    /// access rests on case names is accepted here and owes the returned
    /// `CaseGoal`; the caller settles its verdict by proof.
    pub(crate) fn uses(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        omission_transfers: &omission::OmissionTransfers,
        empty_contracts: &terminal_semantics::inhabitation::TerminalContracts<'_>,
        empty_types: &terminal_semantics::inhabitation::Inhabitation,
    ) -> Checked<(Vec<StorageUse>, Vec<CaseGoal>)> {
        let mut uses = Vec::new();
        let mut goals = Vec::new();
        let mut reaching_pool = ReachingPool::default();
        let mut solved_init = SolvedInitialization::default();
        let holes = self.initialization_holes(references, tables, omission_transfers)?;
        let touches = self.touches(references, tables, false)?;
        let share_solved = touches.len() > 1;
        for touch in touches {
            if self.consumes_hole(references, tables, &holes, &touch)? {
                uses.push(StorageUse {
                    at: touch.at,
                    verdict: Err(refusal(
                        RefusalReason::Unestablished,
                        self.machine,
                        touch.at,
                        "a mutable literal's omitted field is used or leaves scope before it is initialized",
                    )),
                });
                continue;
            }
            if !touch.judged {
                continue;
            }
            let point = self.point(&touch)?;
            let mut judge = || {
                // Direct assignment transfers the literal's populated fields and
                // its vacancies together. All other whole stores consume a value.
                let transfers_initialization = matches!(touch.at, Construct::Operation(op)
                    if tables.mutable_omission_stores.binary_search_by_key(&op, |(_, store)| *store).is_ok());
                self.judged_with_pool(
                    references,
                    tables,
                    if transfers_initialization {
                        &[]
                    } else {
                        &touch.used
                    },
                    &touch.named,
                    (touch.block, touch.up_to),
                    touch.how,
                    point,
                    &mut reaching_pool,
                    share_solved.then_some(&mut solved_init),
                    touch.at,
                )
            };
            let verdict = match (touch.how, touch.used.first()) {
                (Touching::Empty { source, path }, _) => {
                    let root_type = self.root_type(source, touch.at)?;
                    if self
                        .lowered
                        .structural_parameters
                        .iter()
                        .chain(self.lowered.block_structural_parameters())
                        .any(|parameter| {
                            parameter.place == source
                                && parameter.access
                                    == terminal_psi::StructuralAccess::WriteOnlyBorrow
                        })
                    {
                        Err(refusal(
                            RefusalReason::Unestablished,
                            self.machine,
                            touch.at,
                            "an empty observation cannot read write-only storage",
                        ))
                    } else if empty_types.declared_path_status(empty_contracts, root_type, path)
                        != terminal_semantics::inhabitation::Status::ProvedEmpty
                    {
                        Err(refusal(
                            RefusalReason::Unestablished,
                            self.machine,
                            touch.at,
                            "an empty observation has no proof that its actual subject is empty",
                        ))
                    } else {
                        judge()?
                    }
                }
                (Touching::Dispatch(edges), Some(subject)) => {
                    match self.roster(subject, edges, touch.at)? {
                        Ok(()) => judge()?,
                        Err(missing) => Err(missing),
                    }
                }
                (Touching::Dispatch(_), None) => {
                    return Err(self.foreign(touch.at, "a dispatch names no subject"));
                }
                (Touching::Whole | Touching::Leaf | Touching::Membership, _) => judge()?,
                (Touching::Retirement, _) => unreachable!("retirement is a release, not a read"),
            };
            let verdict = verdict.map(|names| {
                if !names.is_empty() {
                    goals.push(CaseGoal {
                        at: touch.at,
                        point,
                        names,
                    });
                }
            });
            uses.push(StorageUse {
                at: touch.at,
                verdict,
            });
        }
        Ok((uses, goals))
    }

    /// Whether the window is still open at the point before `touch`: on
    /// some path the last write that could close it is the one that opened
    /// it.
    pub(in crate::storage::places) fn open_at(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        place: &Backing,
        by: OperationId,
        restored: &[OperationId],
        touch: &Touch<'_>,
    ) -> Checked<bool> {
        let mut budget = self.budget();
        budget.used = Some(self.point(touch)?);
        Ok(matches!(
            self.reaching(
                references,
                tables,
                Asked::Window {
                    backing: place,
                    by,
                    restored,
                    established_uses: &[],
                },
                (touch.block, touch.up_to),
                &mut budget,
                touch.at,
            )?,
            Reached::Open | Reached::PossiblyOpen
        ))
    }

    /// Coalesce a partial write with an earlier window only if that window
    /// is open on every arrival and the write itself leaves it open.
    fn write_within_window(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        window: &Window,
        write: &Window,
        established_uses: &[(BlockId, usize)],
    ) -> Checked<bool> {
        if window.owner != write.owner
            || !window.backing.definitely_contains(&write.backing)
            || !write.backing.definitely_contains(&window.backing)
        {
            return Ok(false);
        }
        let operation = write.opened_by;
        let concerns = Construct::Operation(operation);
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "an operation has no point before it"))?;
        for position in [before, after] {
            let mut budget = self.budget();
            budget.used = Some(self.block_point(block, position)?);
            if self.reaching(
                references,
                tables,
                Asked::Window {
                    backing: &window.backing,
                    by: window.opened_by,
                    restored: window.restored,
                    established_uses,
                },
                (block, position),
                &mut budget,
                concerns,
            )? != Reached::Open
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A field write inside a pending recast initializes the target. A later
    /// write that breaks an established value starts an ordinary mutation window.
    pub(crate) fn independent_windows<'w, 'writes>(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        windows: &'w [Window<'writes>],
    ) -> Checked<Vec<&'w Window<'writes>>> {
        if windows.len() < 2
            || !windows
                .iter()
                .any(|window| window.origin == WindowOrigin::Mutation)
        {
            return Ok(windows.iter().collect());
        }
        // Only equal owners can coalesce. Sort positions, keeping the original
        // order within each group for both reachability queries and refusals.
        let mut positions = (0..windows.len()).collect::<Vec<_>>();
        positions.sort_unstable_by(|&left, &right| {
            windows[left]
                .owner
                .key()
                .cmp(&windows[right].owner.key())
                .then(left.cmp(&right))
        });
        let mut groups = vec![0..0; windows.len()];
        let mut start = 0;
        for group in positions.chunk_by(|&left, &right| windows[left].owner == windows[right].owner)
        {
            let end = start + group.len();
            if group.len() > 1
                && group
                    .iter()
                    .any(|&position| windows[position].origin == WindowOrigin::Mutation)
            {
                for &position in group {
                    groups[position] = start..end;
                }
            }
            start = end;
        }
        let mut recasts = Vec::new();
        let mut recast_index = vec![None; windows.len()];
        for (position, window) in windows.iter().enumerate() {
            if window.origin == WindowOrigin::DeferredRecast && !groups[position].is_empty() {
                recast_index[position] = Some(recasts.len());
                recasts.push(window);
            }
        }
        let mut raw_uses = Vec::new();
        if !recasts.is_empty() {
            self.visit_consumptions(references, tables, &recasts, |index, _, touch, _| {
                let point = match touch.at {
                    Construct::Operation(operation) => ProgramPoint::AfterOperation(operation),
                    Construct::Machine
                    | Construct::Block(_)
                    | Construct::Edge(_)
                    | Construct::Value(_)
                    | Construct::Place(_)
                    | Construct::Obligation(_)
                    | Construct::Invocation(_) => self.point(touch)?,
                };
                raw_uses.push((index as u32, self.graph.locate(point)?));
                Ok(())
            })?;
        }
        let established_uses = RecastUseBuckets::build(recasts.len(), &raw_uses);

        let mut independent: Vec<&Window> = Vec::with_capacity(windows.len());
        let mut retained_mutations = InlineBitset::new();
        'next: for (position, window) in windows.iter().enumerate() {
            if window.origin == WindowOrigin::Mutation {
                let peers = &positions[groups[position].clone()];
                for &peer in peers {
                    let Some(index) = recast_index[peer] else {
                        continue;
                    };
                    if self.write_within_window(
                        references,
                        tables,
                        recasts[index],
                        window,
                        established_uses.uses_for(index),
                    )? {
                        continue 'next;
                    }
                }
                for &peer in peers {
                    if peer >= position {
                        break;
                    }
                    if retained_mutations.contains(peer)
                        && self.write_within_window(
                            references,
                            tables,
                            &windows[peer],
                            window,
                            &[],
                        )?
                    {
                        continue 'next;
                    }
                }
                retained_mutations.insert(position);
            }
            independent.push(window);
        }
        Ok(independent)
    }

    /// Whether `touch` is a consumption point of `window` that the window
    /// reaches open. dependent_values.md, "Invariant windows": "The domain
    /// must be proved again at the next consumption point".
    ///
    /// A window a store opened is on a value that was established, and is
    /// consumed where that value is relied on as a member of its domain:
    ///
    /// - "A read relying on the domain or a dependent coupling.": a whole
    ///   read of the place or of a place that contains it (a whole copy, a
    ///   record operand, a record stored into another place), which
    ///   supplies the value under its type; and a field read, or a
    ///   dispatch's bound payload, beneath the place that takes a clause of
    ///   its storage's type as a premise. A field read or a dispatch that
    ///   takes none, and a case test, learn nothing from the domain and
    ///   consume nothing.
    /// - "Borrow creation or a call consuming the affected domain.": a
    ///   call's record argument that is the place or contains it.
    /// - "Transfer, return, scope expiration or loan handback releasing the
    ///   relevant custody or supplying a value under that domain.": a
    ///   record return and a record passed on an edge.
    ///
    /// - "Boundary/capability-carrying calls that may observe or expose the
    ///   affected storage", and scope expiration: every call, and every
    ///   return or terminal transfer, consumes every window open there.
    ///
    /// "A call need not close an unrelated domain window when its complete
    /// access, effect and outcome contracts prove that it cannot observe or
    /// expose the broken coupling ... Unknown access/effects are treated
    /// conservatively." The tables hold no callee summary, so nothing here
    /// proves a call unrelated, and none is treated as one.
    ///
    /// A window a zero establishment opened is on storage that holds no
    /// valid value yet: "A zeroed storage representation can be accessed as
    /// an established value only after its default-domain obligations
    /// hold." Every read under its root that still observes a leaf the
    /// declaration zeroed consumes it, a field read included.
    /// Whether `formal` displays `broken_domain` directly or on its referent
    /// (including through any domain whose prerequisites require `broken_domain`).
    fn formal_requires_domain(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
        broken_domain: semantic_vocabulary::StructuralDomainId,
    ) -> bool {
        let implies_broken = |id: semantic_vocabulary::StructuralDomainId| {
            id == broken_domain
                || !self
                    .module
                    .structural_domain(id)
                    .and_then(|row| {
                        row.required_domain_closure(&self.module.types.structural_domains)
                    })
                    .is_some_and(|closure| closure.iter().all(|node| node.id != broken_domain))
        };
        formal.qualifications.iter().copied().any(implies_broken)
            || formal
                .projected_qualifications
                .iter()
                .chain(&formal.additional_input_qualifications)
                .filter(|row| {
                    row.path.is_empty()
                        || row.path.as_ref() == [terminal_psi::StructuralPathSegment::Referent]
                        || row.path.as_ref() == [terminal_psi::StructuralPathSegment::AllElements]
                })
                .any(|row| implies_broken(row.domain))
    }

    /// Whether `edge` carries a weakening `StructuralQualificationChange` on
    /// `place` producing an exclusive mutable/write-only reference that no
    /// longer displays `broken_domain`.
    fn edge_erases_domain(
        &self,
        edge: EdgeId,
        target: BlockId,
        place: PlaceId,
        broken_domain: semantic_vocabulary::StructuralDomainId,
    ) -> Checked<bool> {
        use terminal_psi::{StructuralAccess, StructuralTypeShape};
        let Some(change) = self
            .module
            .types
            .structural_qualification_changes
            .iter()
            .find(|row| row.machine == self.machine && row.edge == edge && row.source == place)
        else {
            return Ok(false);
        };
        let block = self.block(target)?;
        let Some(dest) = block
            .structural_parameters
            .iter()
            .find(|formal| formal.place == change.destination)
        else {
            return Ok(false);
        };
        let exclusive = matches!(
            dest.access,
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
        ) || matches!(
            self.declaration(dest.structural_type, Construct::Edge(edge))?
                .shape,
            StructuralTypeShape::Reference {
                access: StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow,
                ..
            } | StructuralTypeShape::ElementView {
                access: Some(StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow),
                ..
            }
        );
        Ok(exclusive && !self.formal_requires_domain(dest, broken_domain))
    }

    /// Whether a weakening reference formation (`@mutable p as -D`), its
    /// erasure jump, or retiring that temporary weakened reference preserves
    /// an open named-domain window on `p` without consuming `D` early.
    fn weakening_cast_preserves_open_window(
        &self,
        touch: &Touch<'_>,
        backings: &TouchBackings,
        window: &Window,
    ) -> Checked<bool> {
        use terminal_psi::{StructuralAccess, StructuralTypeShape};
        if window.origin != WindowOrigin::Mutation
            || touch.releases
            || touch.cleanup.is_some()
            || !backings.relied.is_empty()
        {
            return Ok(false);
        }
        let Some(broken_domain) = window.owner.requirement.domain() else {
            return Ok(false);
        };
        let watched = &window.backing;
        match touch.at {
            Construct::Operation(op_id) => {
                let operation = self.operation(op_id, touch.at)?;
                match &operation.kind {
                    OperationKind::EstablishReference { .. } => {
                        let Some(produced) = operation.result.structural() else {
                            return Ok(false);
                        };
                        if !matches!(
                            self.declaration(produced.structural_type, touch.at)?.shape,
                            StructuralTypeShape::Reference {
                                access: StructuralAccess::MutableBorrow
                                    | StructuralAccess::WriteOnlyBorrow,
                                ..
                            }
                        ) {
                            return Ok(false);
                        }
                        if backings.used.iter().any(|used| {
                            crate::places::overlap(&self.field_overlaps, used, watched)
                                && used.strictly_contains(watched)
                        }) {
                            return Ok(false);
                        }
                        let block = self.block(touch.block)?;
                        if block.operations[touch.up_to + 1..].iter().any(|later| {
                            later.kind.storage_uses().into_iter().any(|(used, _)| {
                                use terminal_psi::StructuralStorageUse;
                                matches!(
                                    used,
                                    StructuralStorageUse::Place(root)
                                        | StructuralStorageUse::Canonical { root, .. }
                                        | StructuralStorageUse::ObservedField { root, .. }
                                        if root == produced.place
                                ) || matches!(
                                    used,
                                    StructuralStorageUse::Projection(proj)
                                        | StructuralStorageUse::Element { descriptor: proj, .. }
                                        if proj.root == produced.place
                                )
                            })
                        }) {
                            return Ok(false);
                        }
                        let Terminator::Jump {
                            edge,
                            target,
                            structural_arguments,
                            ..
                        } = &block.terminator
                        else {
                            return Ok(false);
                        };
                        let passed = structural_arguments
                            .iter()
                            .any(|arg| arg.place == produced.place && arg.path.is_empty());
                        Ok(passed
                            && self.edge_erases_domain(
                                *edge,
                                *target,
                                produced.place,
                                broken_domain,
                            )?)
                    }
                    OperationKind::ReleaseReference { source, path } if path.is_empty() => {
                        if backings.used.iter().any(|used| {
                            crate::places::overlap(&self.field_overlaps, used, watched)
                                && used.strictly_contains(watched)
                        }) {
                            return Ok(false);
                        }
                        let StructuralPlaceKind::BlockParameter { block, .. } =
                            self.root_kind(*source, touch.at)?
                        else {
                            return Ok(false);
                        };
                        let Some(formal) = self
                            .block(block)?
                            .structural_parameters
                            .iter()
                            .find(|formal| formal.place == *source)
                        else {
                            return Ok(false);
                        };
                        let exclusive = matches!(
                            self.declaration(formal.structural_type, touch.at)?.shape,
                            StructuralTypeShape::Reference {
                                access: StructuralAccess::MutableBorrow
                                    | StructuralAccess::WriteOnlyBorrow,
                                ..
                            }
                        );
                        Ok(exclusive && !self.formal_requires_domain(formal, broken_domain))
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
                    | OperationKind::MoveStructuralField { .. }
                    | OperationKind::StoreStructuralField { .. }
                    | OperationKind::EstablishScalarCase { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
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
                    | OperationKind::EstablishRecord { .. }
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
                    | OperationKind::ScalarSelect { .. }
                    | OperationKind::ScalarClassify { .. }
                    | OperationKind::ScalarDeclassify { .. }
                    | OperationKind::ReclassifyStorage { .. }
                    | OperationKind::AtomicFence { .. } => Ok(false),
                }
            }
            Construct::Edge(edge) => {
                let Terminator::Jump {
                    edge: jump_edge,
                    target,
                    structural_arguments,
                    ..
                } = &self.block(touch.block)?.terminator
                else {
                    return Ok(false);
                };
                if *jump_edge != edge || structural_arguments.len() != backings.used.len() {
                    return Ok(false);
                }
                for (arg, used) in structural_arguments.iter().zip(&backings.used) {
                    if !crate::places::overlap(&self.field_overlaps, used, watched) {
                        continue;
                    }
                    if used.strictly_contains(watched)
                        || !arg.path.is_empty()
                        || !self.edge_erases_domain(edge, *target, arg.place, broken_domain)?
                    {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Construct::Machine
            | Construct::Block(_)
            | Construct::Value(_)
            | Construct::Place(_)
            | Construct::Obligation(_)
            | Construct::Invocation(_) => Ok(false),
        }
    }

    /// Whether a checked call operation may execute while `window` is open
    /// without consuming `window` before the call:
    ///
    /// - Its complete contract excludes boundary reach, synchronous entries,
    ///   suspension, blocking, entry claims, callbacks and opaque capabilities
    ///   (`dependent_values.md`, "Invariant windows").
    /// - Each argument is either disjoint from `window.backing`, or (only for a
    ///   named domain window, never a data type's default domain) lends an
    ///   exclusive mutable/write-only view of `window.backing` (or a subplace)
    ///   to a formal that does not require the broken domain
    ///   (`dependent_values.md`, "Contract-based repair").
    fn call_preserves_open_window(
        &self,
        touch: &Touch<'_>,
        backings: &TouchBackings,
        window: &Window,
    ) -> Checked<bool> {
        use terminal_psi::{StructuralAccess, StructuralTypeShape, TargetMachineCallable};

        if matches!(
            window.origin,
            WindowOrigin::RawStorage | WindowOrigin::DeferredRecast
        ) || !touch.releases
            || touch.cleanup.is_some()
        {
            return Ok(false);
        }
        let Construct::Operation(op_id) = touch.at else {
            return Ok(false);
        };
        let operation = self.operation(op_id, touch.at)?;
        if operation.suspension_crossing.is_some() {
            return Ok(false);
        }
        let Some(call) = operation.declared_invocation() else {
            return Ok(false);
        };
        let TargetMachineCallable::Machine(callee) = call.callee else {
            return Ok(false);
        };
        let Some(contract) = self
            .module
            .invocation_machine_contract(callee, call.required_contract)
        else {
            return Ok(false);
        };
        if !contract.published_service_ceiling.is_empty()
            || !contract.published_synchronous_entries.is_empty()
            || contract.published_may_suspend
            || contract.published_may_block
            || !contract.entry_claims.is_empty()
            || !contract.content_entry_claims.is_empty()
            || contract.closed_reach_application.is_some()
            || call.structural_arguments.len() != contract.structural_parameters.len()
            || backings.used.len() != contract.structural_parameters.len()
        {
            return Ok(false);
        }
        if !backings.relied.is_empty() {
            return Ok(false);
        }
        // Reject opaque/capability/atomic/generic carriers conservatively:
        // their hidden state or callbacks could observe or expose storage.
        let mut pending: Vec<_> = contract
            .structural_parameters
            .iter()
            .map(|formal| formal.structural_type)
            .collect();
        let mut visited = Vec::with_capacity(pending.len());
        while let Some(ty) = pending.pop() {
            if visited.contains(&ty) {
                continue;
            }
            visited.push(ty);
            let declaration = self.declaration(ty, touch.at)?;
            match &declaration.shape {
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => return Ok(false),
                StructuralTypeShape::Reference { referent, .. }
                | StructuralTypeShape::FixedArray {
                    element: referent, ..
                }
                | StructuralTypeShape::ElementView {
                    element: referent, ..
                } => pending.push(*referent),
                StructuralTypeShape::Record { .. }
                | terminal_psi::sum_or_mixed_shape_pattern!() => {
                    pending.extend(
                        declaration
                            .shape
                            .fields()
                            .filter_map(|field| field.field_type.as_structural()),
                    );
                }
                StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::ByteSequence(_) => {}
            }
        }
        let watched = &window.backing;
        for (used, formal) in backings.used.iter().zip(&contract.structural_parameters) {
            if !crate::places::overlap(&self.field_overlaps, used, watched) {
                continue;
            }
            if window.origin != WindowOrigin::Mutation {
                return Ok(false);
            }
            let Some(broken_domain) = window.owner.requirement.domain() else {
                // Data type default domains must hold on arrival.
                return Ok(false);
            };
            if !matches!(
                formal.access,
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
            ) || used.strictly_contains(watched)
            {
                return Ok(false);
            }
            if self.formal_requires_domain(formal, broken_domain) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(in crate::storage::places) fn consumes(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        touch: &Touch<'_>,
        backings: &TouchBackings,
        window: &Window,
    ) -> Checked<bool> {
        if matches!(touch.how, Touching::Retirement)
            && window.origin != WindowOrigin::MutableLiteral
        {
            return Ok(false);
        }
        let watched = &window.backing;
        // A deferred exclusive recast covers initialized storage. Its
        // representation check proves each field admits the source bits.
        // Reading a scalar strictly inside that view can establish the
        // aggregate predicate, provided the read borrows no predicate from it.
        if window.origin == WindowOrigin::DeferredRecast
            && matches!(touch.how, Touching::Leaf)
            && backings.relied.is_empty()
            && matches!(backings.used.as_slice(), [used] if watched.strictly_contains(used))
        {
            return Ok(false);
        }
        if self.call_preserves_open_window(touch, backings, window)?
            || self.weakening_cast_preserves_open_window(touch, backings, window)?
        {
            return Ok(false);
        }
        if let WindowOrigin::InitializationOperand(store) = window.origin
            && touch.at == Construct::Operation(store)
        {
            return Ok(false);
        }
        let released = touch.releases
            && matches!(
                window.origin,
                WindowOrigin::Mutation | WindowOrigin::MutableLiteral
            );
        let aimed = released
            || backings.used.iter().any(|used| {
                crate::places::overlap(&self.field_overlaps, used, watched)
                    && (window.origin != WindowOrigin::Mutation
                        || matches!(touch.how, Touching::Whole) && !watched.strictly_contains(used))
            })
            || backings
                .relied
                .iter()
                .any(|leaf| crate::places::overlap(&self.field_overlaps, leaf, watched));
        if !aimed
            || !self.open_at(
                references,
                tables,
                watched,
                window.opened_by,
                window.restored,
                touch,
            )?
        {
            return Ok(false);
        }
        if window.origin != WindowOrigin::RawStorage {
            return Ok(true);
        }
        for (raw, used) in touch.used.iter().zip(&backings.used) {
            if !crate::places::overlap(&self.field_overlaps, used, watched) {
                continue;
            }
            if self.any_leaf(
                raw,
                touch.at,
                references,
                |_, _| false,
                |references, leaf| {
                    let leaf = self.backing_for_touch(references, leaf, touch)?;
                    if crate::places::overlap(&self.field_overlaps, &leaf, watched) {
                        self.open_at(references, tables, &leaf, window.opened_by, &[], touch)
                    } else {
                        Ok(false)
                    }
                },
            )? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(in crate::storage::places) fn backing_for_touch(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        place: &Lineage,
        touch: &Touch<'_>,
    ) -> Checked<Backing> {
        match touch.cleanup {
            Some((edge, ordinal)) => {
                self.cleanup_backing(references, place, edge, ordinal, touch.at)
            }
            None => self.backing(references, place, touch.block, touch.up_to, touch.at),
        }
    }

    pub(in crate::storage::places) fn block_point(
        &self,
        block: BlockId,
        up_to: usize,
    ) -> Checked<ProgramPoint> {
        let operations = &self.block(block)?.operations;
        Ok(match operations[..up_to.min(operations.len())].last() {
            Some(operation) => ProgramPoint::AfterOperation(operation.id),
            None => ProgramPoint::BlockEntry(block),
        })
    }

    /// The point a clause is proved at for a consumption: on the edge of a
    /// terminator that has one, and otherwise just before the operation or
    /// at the end of the block.
    pub(in crate::storage::places) fn point(&self, touch: &Touch<'_>) -> Checked<ProgramPoint> {
        if let Some((edge, action_ordinal)) = touch.cleanup {
            return Ok(ProgramPoint::BeforeCleanup {
                edge,
                action_ordinal,
            });
        }
        if let Construct::Edge(edge) = touch.at {
            return Ok(ProgramPoint::Edge(edge));
        }
        self.block_point(touch.block, touch.up_to)
    }

    /// Every consumption point each window reaches open, in block and
    /// operation order, with the window's clause stated over what its place
    /// holds there. The clause is proved again at each of them.
    pub(crate) fn consumptions(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        windows: &[&Window],
    ) -> Checked<Vec<Consumption>> {
        let mut found = Vec::new();
        self.visit_consumptions(
            references,
            tables,
            windows,
            |index, window, touch, references| {
                let point = self.point(touch)?;
                found.push(Consumption {
                    window: index,
                    at: touch.at,
                    point,
                    goal: self.stated(
                        references,
                        tables,
                        &window.owner,
                        touch.block,
                        touch.up_to,
                        point,
                        Construct::Obligation(window.obligation),
                    ),
                });
                Ok(())
            },
        )?;
        Ok(found)
    }

    fn visit_consumptions(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        windows: &[&Window],
        mut visit: impl FnMut(usize, &Window, &Touch<'_>, &mut DescriptorAnalysis<'a>) -> Checked<()>,
    ) -> Checked<()> {
        if windows.is_empty() {
            return Ok(());
        }
        for touch in self.touches(references, tables, true)? {
            let backings = TouchBackings {
                used: touch
                    .used
                    .iter()
                    .map(|place| self.backing_for_touch(references, place, &touch))
                    .collect::<Checked<Vec<_>>>()?,
                relied: touch
                    .relied
                    .iter()
                    .map(|place| self.backing_for_touch(references, place, &touch))
                    .collect::<Checked<Vec<_>>>()?,
            };
            for (position, window) in windows.iter().enumerate() {
                if !self.consumes(references, tables, &touch, &backings, window)? {
                    continue;
                }
                visit(position, window, &touch, references)?;
            }
        }
        Ok(())
    }
}

/// Flat 2-allocation CSR of sorted, deduplicated consumption locations per recast window.
struct RecastUseBuckets {
    offsets: Vec<u32>, // Length `recast_count + 1` (or empty); slices into `points`.
    points: Vec<(BlockId, usize)>, // Sorted, deduplicated `(block, op_index)` consumption sites per recast window.
}

impl RecastUseBuckets {
    fn build(recast_count: usize, pairs: &[(u32, (BlockId, usize))]) -> Self {
        if recast_count == 0 || pairs.is_empty() {
            return Self {
                offsets: Vec::new(),
                points: Vec::new(),
            };
        }
        let mut offsets = vec![0u32; recast_count + 1];
        for &(recast_index, _) in pairs {
            let slot = recast_index as usize;
            if slot < recast_count {
                offsets[slot + 1] += 1;
            }
        }
        let mut total = 0u32;
        for count in &mut offsets[1..] {
            total += *count;
            *count = total;
        }
        if total == 0 {
            return Self {
                offsets: Vec::new(),
                points: Vec::new(),
            };
        }
        let mut points = vec![pairs[0].1; total as usize];
        for &(recast_index, located) in pairs {
            let slot = recast_index as usize;
            if slot < recast_count {
                let write_index = offsets[slot] as usize;
                points[write_index] = located;
                offsets[slot] = (write_index + 1) as u32;
            }
        }
        offsets.copy_within(0..recast_count, 1);
        offsets[0] = 0;

        let mut write_pos = 0usize;
        let mut prev_end = 0usize;
        for slot in 0..recast_count {
            let orig_start = prev_end;
            let orig_end = offsets[slot + 1] as usize;
            prev_end = orig_end;
            offsets[slot] = write_pos as u32;
            let slice = &mut points[orig_start..orig_end];
            if slice.len() > 1 && !slice.is_sorted() {
                slice.sort_unstable();
            }
            let mut last: Option<(BlockId, usize)> = None;
            for read_pos in orig_start..orig_end {
                let item = points[read_pos];
                if last != Some(item) {
                    points[write_pos] = item;
                    write_pos += 1;
                    last = Some(item);
                }
            }
        }
        offsets[recast_count] = write_pos as u32;
        points.truncate(write_pos);
        Self { offsets, points }
    }

    fn uses_for(&self, index: usize) -> &[(BlockId, usize)] {
        let Some(&start) = self.offsets.get(index) else {
            return &[];
        };
        let Some(&end) = self.offsets.get(index + 1) else {
            return &[];
        };
        &self.points[start as usize..end as usize]
    }
}

#[cfg(test)]
mod tests {
    use super::RecastUseBuckets;
    use semantic_vocabulary::BlockId;

    #[test]
    fn recast_use_buckets_sorts_dedups_and_compacts_sparse_recasts() {
        let block_1 = BlockId::new(1).expect("nonzero block id");
        let block_2 = BlockId::new(2).expect("nonzero block id");
        let pairs = [
            (2u32, (block_2, 5usize)),
            (0, (block_2, 1)),
            (2, (block_1, 3)),
            (0, (block_1, 4)),
            (2, (block_2, 5)),
            (0, (block_1, 4)),
        ];
        let buckets = RecastUseBuckets::build(4, &pairs);

        assert_eq!(buckets.uses_for(0), &[(block_1, 4), (block_2, 1)]);
        assert_eq!(buckets.uses_for(1), &[]);
        assert_eq!(buckets.uses_for(2), &[(block_1, 3), (block_2, 5)]);
        assert_eq!(buckets.uses_for(3), &[]);
        assert_eq!(buckets.uses_for(4), &[]);

        let empty = RecastUseBuckets::build(3, &[]);
        assert_eq!(empty.uses_for(0), &[]);
    }
}
