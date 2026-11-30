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
    ) -> Checked<Vec<Touch<'a>>> {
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
                // ponytail: one scan of the invocation table per operation;
                // an operation column if machines grow.
                let releases = tables
                    .invocations
                    .values()
                    .any(|invocation| invocation.site == InvocationSite::Operation(operation.id));
                if !judged && !releases {
                    continue;
                }
                let mut relied = Vec::new();
                let how = if let Some(leaf) = self.read_leaf(operation)? {
                    if !self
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
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    {
                        let used = vec![self.argument(&cleanup.subject, Construct::Edge(edge))?];
                        touches.push(Touch {
                            cleanup: Some((edge, crate::position(ordinal, self.machine)?)),
                            at: Construct::Edge(edge),
                            block: block.id,
                            up_to: block.operations.len(),
                            named: used.clone(),
                            used,
                            relied: Vec::new(),
                            how: Touching::Whole,
                            judged: true,
                            releases: true,
                        });
                    }
                }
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
                    for (_, leaf, _) in self.payload_premises(references, tables, block)? {
                        if !relied.contains(&leaf) {
                            relied.push(leaf);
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
                Terminator::Jump {
                    edge,
                    structural_arguments,
                    ..
                }
                | Terminator::ExternalCompletion {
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
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    if !when_true.structural_arguments.is_empty()
                        || !when_false.structural_arguments.is_empty()
                    {
                        return Err(self.unsupported(
                            Construct::Block(block.id),
                            "storage passed on a conditional edge",
                        ));
                    }
                    continue;
                }
                Terminator::Return { edge, .. } | Terminator::ReturnUnit { edge, .. } => {
                    (*edge, Vec::new())
                }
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
        empty_contracts: &terminal_semantics::inhabitation::TerminalContracts<'_>,
        empty_types: &terminal_semantics::inhabitation::Inhabitation,
    ) -> Checked<(Vec<StorageUse>, Vec<CaseGoal>)> {
        let mut uses = Vec::new();
        let mut goals = Vec::new();
        for touch in self.touches(references, tables)? {
            if !touch.judged {
                continue;
            }
            let point = self.point(&touch)?;
            let mut judge = || {
                self.judged(
                    references,
                    tables,
                    &touch.used,
                    &touch.named,
                    (touch.block, touch.up_to),
                    touch.how,
                    point,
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
        Ok(self.reaching(
            references,
            tables,
            Asked::Window {
                backing: place,
                by,
                restored,
            },
            (touch.block, touch.up_to),
            &mut budget,
            touch.at,
        )? == Reached::Open)
    }

    /// Whether `window` is open just before `operation`.
    pub(crate) fn open_before(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        window: &Window,
        operation: OperationId,
    ) -> Checked<bool> {
        let concerns = Construct::Operation(operation);
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "an operation has no point before it"))?;
        let operations = &self.block(block)?.operations;
        let mut budget = self.budget();
        budget.used = Some(
            before
                .checked_sub(1)
                .map_or(ProgramPoint::BlockEntry(block), |previous| {
                    ProgramPoint::AfterOperation(operations[previous].id)
                }),
        );
        Ok(self.reaching(
            references,
            tables,
            Asked::Window {
                backing: &window.backing,
                by: window.opened_by,
                restored: &window.restored,
            },
            (block, before),
            &mut budget,
            concerns,
        )? == Reached::Open)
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
    pub(in crate::storage::places) fn consumes(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        touch: &Touch<'_>,
        backings: &TouchBackings,
        window: &Window,
    ) -> Checked<bool> {
        let watched = &window.backing;
        let released = touch.releases && !window.initial;
        let aimed = released
            || backings.used.iter().any(|used| {
                overlap(used, watched)
                    && (window.initial
                        || matches!(touch.how, Touching::Whole) && !watched.strictly_contains(used))
            })
            || backings.relied.iter().any(|leaf| overlap(leaf, watched));
        if !aimed
            || !self.open_at(
                references,
                tables,
                watched,
                window.opened_by,
                &window.restored,
                touch,
            )?
        {
            return Ok(false);
        }
        if !window.initial {
            return Ok(true);
        }
        for (raw, used) in touch.used.iter().zip(&backings.used) {
            if !overlap(used, watched) {
                continue;
            }
            if self.any_leaf(
                raw,
                touch.at,
                references,
                |_, _| false,
                |references, leaf| {
                    let leaf = self.backing_for_touch(references, leaf, touch)?;
                    if overlap(&leaf, watched) {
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
        windows: &[Window],
    ) -> Checked<Vec<Consumption>> {
        let mut found = Vec::new();
        if windows.is_empty() {
            return Ok(found);
        }
        for touch in self.touches(references, tables)? {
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
                found.push(Consumption {
                    window: position,
                    at: touch.at,
                    point: self.point(&touch)?,
                    goal: self.stated(
                        references,
                        tables,
                        &window.owner,
                        touch.block,
                        touch.up_to,
                        self.point(&touch)?,
                        Construct::Obligation(window.obligation),
                    ),
                });
            }
        }
        Ok(found)
    }
}
