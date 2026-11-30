use super::*;

/// Plans only no-code affine storage, including each receiving region's store
/// disposition. The producer installs these dispositions before verification.
/// Selected owned consumers require the module-aware entry point. Conserved
/// claims and borrowed extraction retain their independent contracts.
pub fn plan(machine: &TerminalMachine, types: &[StructuralTypeDeclaration]) -> Result<Plan, Error> {
    analyze(machine, types, false, None, None, None)
}

/// Whether the module's type permissions keep every nested ownership
/// obligation (`validate_type_permissions`), checked once on first use.
pub(crate) type TypePermissions = std::sync::OnceLock<Result<(), Error>>;

/// The shared answer for `types`, checking them on the first request.
pub(crate) fn checked_type_permissions(
    permissions: &TypePermissions,
    types: &[StructuralTypeDeclaration],
) -> Result<(), Error> {
    permissions
        .get_or_init(|| validate_type_permissions(types))
        .clone()
}

/// Where a walk takes its machine's borrowed-storage closure from when a
/// `ModuleAnalyses` bundle built it. A trait object lets `MachineAffine`
/// borrow the bundle without naming the bundle's module lifetime.
pub(super) trait BorrowedStorageClosure {
    fn borrowed_storage_closure(
        &self,
        root: semantic_vocabulary::MachineId,
    ) -> Result<
        crate::module_analyses::DescriptorRows<'_>,
        crate::descriptor_results::DescriptorGraphError,
    >;

    /// A borrowed-storage analysis of rows this bundle returned, sharing the
    /// bundle's callee summaries where the rows allow it.
    fn borrowed_storage_analysis<'a>(
        &'a self,
        rows: &'a crate::module_analyses::DescriptorRows<'_>,
    ) -> crate::descriptor_results::DescriptorAnalysis<'a>;
}

impl BorrowedStorageClosure for crate::module_analyses::ModuleAnalyses<'_> {
    fn borrowed_storage_closure(
        &self,
        root: semantic_vocabulary::MachineId,
    ) -> Result<
        crate::module_analyses::DescriptorRows<'_>,
        crate::descriptor_results::DescriptorGraphError,
    > {
        self.descriptor_closure(
            crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
            [root],
        )
    }

    fn borrowed_storage_analysis<'a>(
        &'a self,
        rows: &'a crate::module_analyses::DescriptorRows<'_>,
    ) -> crate::descriptor_results::DescriptorAnalysis<'a> {
        self.analysis(
            crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
            rows,
        )
    }
}

/// The affine walks of one machine in one module. Every walk that needs
/// conditional storage reads the same borrowed-storage graph, built from
/// this machine; the first walk builds it and later walks reuse it. A walk
/// made by `ModuleAnalyses::affine` takes that graph from the bundle's
/// shared rows instead of adapting the machine's closure again, and takes
/// callee summaries other walks over the bundle completed. Each answer is
/// the one a walk alone would give.
pub struct MachineAffine<'s> {
    pub(super) nominal_calls: &'s [terminal_psi::generic_calls::NominalCallType],
    pub(super) module: &'s terminal_psi::TerminalModule,
    pub(super) machine: &'s TerminalMachine,
    /// The bundle that builds this machine's closure, or `None` when the walk
    /// builds its own (`terminal_borrowed_storage_graph_from`).
    pub(super) analyses: Option<&'s dyn BorrowedStorageClosure>,
    pub(super) graph: std::cell::OnceCell<
        Result<
            crate::module_analyses::DescriptorRows<'s>,
            crate::descriptor_results::DescriptorGraphError,
        >,
    >,
    /// The call fences and type permissions of the bundle, shared by every
    /// walk over its module.
    pub(super) shared: Option<(&'s fences::CallFences<'s>, &'s TypePermissions)>,
    /// Used only without `shared`.
    pub(super) fences: fences::CallFences<'s>,
}

impl<'s> MachineAffine<'s> {
    pub fn with_nominal_calls(
        mut self,
        rows: &'s [terminal_psi::generic_calls::NominalCallType],
    ) -> Self {
        self.nominal_calls = rows;
        self
    }

    /// The walks of `identity` alone: they build the machine's closure and
    /// replay every callee themselves.
    pub fn new(
        module: &'s terminal_psi::TerminalModule,
        identity: semantic_vocabulary::MachineId,
    ) -> Result<Self, Error> {
        Ok(Self {
            module,
            machine: module_machine(module, identity)?,
            analyses: None,
            nominal_calls: &[],
            graph: std::cell::OnceCell::new(),
            shared: None,
            fences: fences::CallFences::new(module),
        })
    }

    /// The walks of `identity` over the bundle's module (`ModuleAnalyses::affine`).
    pub(crate) fn from_analyses(
        analyses: &'s crate::module_analyses::ModuleAnalyses<'_>,
        identity: semantic_vocabulary::MachineId,
    ) -> Result<Self, Error> {
        let module = analyses.module();
        Ok(Self {
            module,
            machine: module_machine(module, identity)?,
            analyses: Some(analyses),
            nominal_calls: analyses.nominal_calls,
            graph: std::cell::OnceCell::new(),
            shared: Some((&analyses.fences, &analyses.type_permissions)),
            fences: fences::CallFences::new(module),
        })
    }

    /// The bundle's call fences, so every walk over the module shares one;
    /// otherwise this walk's own.
    pub(super) fn fences(&self) -> &fences::CallFences<'s> {
        match self.shared {
            Some((fences, _)) => fences,
            None => &self.fences,
        }
    }

    /// The module's type permissions, checked at most once per bundle and on
    /// every walk without one.
    pub(super) fn type_permissions(&self) -> Result<(), Error> {
        let types = &self.module.types.structural_types;
        match self.shared {
            Some((_, permissions)) => checked_type_permissions(permissions, types),
            None => validate_type_permissions(types),
        }
    }

    pub(super) fn graph(
        &self,
    ) -> Result<
        crate::module_analyses::DescriptorRowView<'_>,
        crate::descriptor_results::DescriptorGraphError,
    > {
        match self.graph.get_or_init(|| match self.analyses {
            Some(analyses) => analyses.borrowed_storage_closure(self.machine.id),
            None => crate::descriptor_results::terminal_borrowed_storage_graph_from(
                self.module,
                [self.machine.id],
                &[],
            )
            .map(crate::module_analyses::DescriptorRows::Owned),
        }) {
            Ok(graph) => Ok(graph.view()),
            Err(failure) => Err(*failure),
        }
    }

    /// A fresh replay over this machine's graph. Over a bundle it takes and
    /// publishes callee summaries through the bundle's table, which refuses
    /// rows a closure with a dynamic call owns (`ModuleSummaries::serves`).
    pub(super) fn references<'r>(
        &'r self,
        graph: crate::module_analyses::DescriptorRowView<'r>,
    ) -> crate::descriptor_results::DescriptorAnalysis<'r> {
        match (self.analyses, self.graph.get()) {
            (Some(analyses), Some(Ok(rows))) => analyses.borrowed_storage_analysis(rows),
            _ => crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
                &self.module.types.structural_types,
                graph,
            ),
        }
    }

    pub(super) fn walk(
        &self,
        bound_output: bool,
        reference_candidates: Option<&crate::reference_ends::Candidates>,
        claim_mode: Option<claims::Mode>,
    ) -> Result<Walked, Error> {
        walk(
            self.machine,
            &self.module.types.structural_types,
            bound_output,
            Some(self),
            reference_candidates,
            claim_mode,
        )
        .map_err(|error| {
            if matches!(error, Error::Unconsumed { .. })
                && let Some(moved) = transferred_input_at(self.module, self.machine, None)
            {
                return Error::Unavailable(moved);
            }
            error
        })
    }

    pub(super) fn analyze(
        &self,
        bound_output: bool,
        reference_candidates: Option<&crate::reference_ends::Candidates>,
        claim_mode: Option<claims::Mode>,
    ) -> Result<Plan, Error> {
        self.walk(bound_output, reference_candidates, claim_mode)
            .map(|walked| walked.plan)
    }

    /// Resolve destructive reference paths with the same descriptor graph as
    /// storage and loan checking. The detached value never owns its lender's home.
    pub fn plan(&self) -> Result<Plan, Error> {
        self.analyze(false, None, None)
    }

    /// Resolve dead descriptor candidates against the same exact ownership
    /// frontier that supplies residual cleanup. Moved or already disposed
    /// leaves are not released again, and borrowed descriptor storage never
    /// grants disposition.
    pub fn plan_reference_ends(
        &self,
        candidates: &crate::reference_ends::Candidates,
    ) -> Result<Plan, Error> {
        self.analyze(false, Some(candidates), None)
    }

    /// Whether a normal edge of the machine invokes an owned cleanup. Only a
    /// walk with claims checks such a cleanup's transfers, so `verify` walks
    /// this machine with its claims.
    pub(super) fn has_owned_cleanup(&self) -> bool {
        self.machine
            .blocks
            .iter()
            .flat_map(|block| block.terminator.cleanup_rosters())
            .any(|(_, actions)| {
                actions
                    .iter()
                    .any(|action| matches!(action, TerminalAffineCleanupAction::InvokeOwned(_)))
            })
    }

    /// The receiving checker reconstructs both the exact backing and its schedule.
    pub fn verify(&self) -> Result<Plan, Error> {
        verify_schedule(
            self.machine,
            self.analyze(
                true,
                None,
                self.has_owned_cleanup().then_some(claims::Mode::Verify),
            )?,
        )
    }

    /// `verify`, and beside its plan what `verify_claims` answers, from one
    /// walk with claims. `verify_claims` walks the machine exactly as `verify`
    /// does when it has an owned cleanup. Otherwise `verify` walks without
    /// claims: the claims change neither the regions the walk tracks nor its
    /// schedule, only add refusals, so the plan of a walk with claims that
    /// succeeds is that plan once its claim rows are taken out. A walk
    /// without claims stops before the blocks of a machine that tracks no
    /// root (`Walked::stops_without_claims`); its plan then holds only the
    /// copyable owned roots, and so does this one. When the walk with claims
    /// refuses, `verify` walks again without them, so its plan or refusal
    /// stays the one it gives alone.
    pub fn verify_with_claims(&self) -> Result<(Plan, Result<ClaimsPlan, Error>), Error> {
        let owned_cleanup = self.has_owned_cleanup();
        let walked = self.walk(true, None, Some(claims::Mode::Verify));
        let Walked {
            mut plan,
            stops_without_claims,
        } = match walked {
            Ok(walked) => walked,
            Err(error) if owned_cleanup => return Err(error),
            Err(error) => return Ok((self.verify()?, Err(error))),
        };
        // As in `verify_claims`: an unavailable place refuses before the
        // claim rows are read.
        let claims = match (plan.unavailable.first(), plan.claims.take()) {
            (Some(unavailable), _) => Err(Error::Unavailable(unavailable.clone())),
            (None, Some(claims)) => Ok(claims),
            (None, None) => Err(Error::malformed("claim receiver lost its plan")),
        };
        if stops_without_claims && !owned_cleanup {
            plan = Plan {
                copyable_owned_roots: plan.copyable_owned_roots,
                ..Plan::default()
            };
        }
        Ok((verify_schedule(self.machine, plan)?, claims))
    }

    /// Emit logical claim rows from the same ownership walk that plans storage.
    pub fn plan_claims(&self) -> Result<ClaimsPlan, Error> {
        self.analyze(false, None, Some(claims::Mode::Publish))?
            .claims
            .ok_or(Error::malformed("claim producer lost its plan"))
    }

    /// Receiving retains authenticated declaration names and reconstructs
    /// every move/call/return without taking the supplied transfer rows as
    /// evidence.
    pub fn verify_claims(&self) -> Result<ClaimsPlan, Error> {
        let plan = self.analyze(true, None, Some(claims::Mode::Verify))?;
        // Finish reconstructing the claim rows before reporting storage debt:
        // malformed transport must still refuse as malformed, while an exact
        // unavailable place is an ordinary ownership error, not missing support.
        if let Some(unavailable) = plan.unavailable.into_iter().next() {
            return Err(Error::Unavailable(unavailable));
        }
        plan.claims
            .ok_or(Error::malformed("claim receiver lost its plan"))
    }
}

/// `MachineAffine::plan` for one walk.
pub fn plan_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<Plan, Error> {
    MachineAffine::new(module, identity)?.plan()
}

/// `MachineAffine::plan_reference_ends` for one walk.
pub fn plan_reference_ends(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
    candidates: &crate::reference_ends::Candidates,
) -> Result<Plan, Error> {
    MachineAffine::new(module, identity)?.plan_reference_ends(candidates)
}

/// Reconstructs the canonical schedule without trusting the supplied actions.
/// The producer's actual output bounds residual enumeration before allocation.
/// Exact equality then checks root/path/type identity, maximality and order.
pub fn verify(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
) -> Result<Plan, Error> {
    verify_schedule(machine, analyze(machine, types, true, None, None, None)?)
}

/// `MachineAffine::verify` for one walk.
pub fn verify_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<Plan, Error> {
    MachineAffine::new(module, identity)?.verify()
}

/// `MachineAffine::plan_claims` for one walk.
pub fn plan_claims_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<ClaimsPlan, Error> {
    MachineAffine::new(module, identity)?.plan_claims()
}

/// `MachineAffine::verify_claims` for one walk.
pub fn verify_claims_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<ClaimsPlan, Error> {
    MachineAffine::new(module, identity)?.verify_claims()
}

pub(super) fn module_machine(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<&TerminalMachine, Error> {
    module
        .machines
        .get(index(identity.get())?)
        .filter(|machine| machine.id == identity)
        .ok_or(Error::malformed(
            "a window's machine is outside its module catalog",
        ))
}

pub(super) fn verify_schedule(machine: &TerminalMachine, plan: Plan) -> Result<Plan, Error> {
    for block in &machine.blocks {
        for (edge, actions) in block.terminator.cleanup_rosters() {
            for action in actions {
                if machine
                    .structural_places
                    .get(index(action.place().get())?)
                    .is_none_or(|place| place.id != action.place())
                {
                    return Err(Error::malformed("cleanup root is outside the machine"));
                }
                // Retirement can end a copyable binding. Whole-root discard
                // consumes an affine obligation from the schedule below.
                if !plan.affine_roots.contains(action.place())
                    && (!matches!(action, TerminalAffineCleanupAction::RetireHome(_))
                        || !plan.copyable_owned_roots.contains(action.place()))
                {
                    return Err(Error::unsupported(
                        "disposal of storage the affine schedule does not own",
                    )
                    .at(Site::Edge(edge)));
                }
            }
            let actual = actions
                .iter()
                .filter(|action| plan.scheduled_roots.contains(action.place()));
            let expected = plan
                .cleanup
                .binary_search_by_key(&edge, |(edge, _)| *edge)
                .ok()
                .map(|position| plan.cleanup[position].1.as_slice())
                .unwrap_or(&[]);
            if !actual
                .zip(expected.iter())
                .all(|(actual, expected)| match (actual, expected) {
                    (
                        TerminalAffineCleanupAction::InvokeOwned(actual),
                        TerminalAffineCleanupAction::InvokeOwned(expected),
                    ) => {
                        // The claim walk checks each transfer against live custody.
                        // The call checker checks the requirement obligations.
                        actual.subject == expected.subject
                            && actual.structural_type == expected.structural_type
                            && actual.cleanup_machine == expected.cleanup_machine
                    }
                    _ => actual == expected,
                })
                || actions
                    .iter()
                    .filter(|action| plan.scheduled_roots.contains(action.place()))
                    .count()
                    != expected.len()
            {
                return Err(Error::malformed(
                    "normal edge affine disposal differs from its canonical schedule",
                ));
            }
        }
    }
    Ok(plan)
}
