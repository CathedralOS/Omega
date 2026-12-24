// Module-aware entry facade (`MachineAffine`) and cleanup-schedule verifier
// that share descriptor graphs, call fences, and type permissions across walks.

use super::*;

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

    /// Sorted `(machine_id, row_index)` table for `module.proofs.assembly_linear_disposals`.
    fn assembly_disposals(&self) -> &[(semantic_vocabulary::MachineId, usize)];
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

    fn assembly_disposals(&self) -> &[(semantic_vocabulary::MachineId, usize)] {
        self.assembly_disposals
            .get_or_init(|| {
                let rows = &self.module().proofs.assembly_linear_disposals;
                if rows.is_empty() {
                    return Vec::new().into_boxed_slice();
                }
                let mut indexed: Vec<_> = rows
                    .iter()
                    .enumerate()
                    .map(|(row_index, row)| (row.machine, row_index))
                    .collect();
                if indexed.len() > 1 && !indexed.is_sorted_by_key(|(machine, _)| *machine) {
                    indexed.sort_by_key(|(machine, _)| *machine);
                }
                indexed.into_boxed_slice()
            })
            .as_ref()
    }
}

pub(super) enum MachineTypeIndex<'s> {
    Borrowed(&'s crate::descriptor_lifetimes::StructuralTypeIndex<'s>),
    Owned(std::cell::OnceCell<crate::descriptor_lifetimes::StructuralTypeIndex<'s>>),
}

impl<'s> MachineTypeIndex<'s> {
    fn get(
        &self,
        types: &'s [StructuralTypeDeclaration],
    ) -> &crate::descriptor_lifetimes::StructuralTypeIndex<'s> {
        match self {
            Self::Borrowed(index) => index,
            Self::Owned(cell) => {
                cell.get_or_init(|| crate::descriptor_lifetimes::StructuralTypeIndex::new(types))
            }
        }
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
    /// Pre-indexed structural type declarations shared from `ModuleAnalyses`,
    /// or built lazily on first walk when constructed standalone.
    pub(super) type_index: MachineTypeIndex<'s>,
    /// The call fences, type permissions, and shared claim catalogue of the
    /// bundle, shared by every walk over its module.
    pub(super) shared: Option<(
        &'s fences::CallFences<'s>,
        &'s TypePermissions,
        &'s std::sync::OnceLock<Result<claims::SharedClaimCatalogue, Error>>,
    )>,
    /// Used only without `shared`.
    pub(super) fences: Option<fences::CallFences<'s>>,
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
            type_index: MachineTypeIndex::Owned(std::cell::OnceCell::new()),
            shared: None,
            fences: Some(fences::CallFences::new(module)),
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
            type_index: MachineTypeIndex::Borrowed(analyses.types()),
            shared: Some((
                &analyses.fences,
                &analyses.type_permissions,
                &analyses.claim_catalogue,
            )),
            fences: None,
        })
    }

    pub(super) fn type_index(&self) -> &crate::descriptor_lifetimes::StructuralTypeIndex<'s> {
        self.type_index.get(&self.module.types.structural_types)
    }

    /// The bundle's call fences, so every walk over the module shares one;
    /// otherwise this walk's own.
    pub(super) fn fences(&self) -> &fences::CallFences<'s> {
        match self.shared {
            Some((fences, _, _)) => fences,
            None => self
                .fences
                .as_ref()
                .expect("standalone MachineAffine initializes its own CallFences"),
        }
    }

    /// The module's type permissions, checked at most once per bundle and on
    /// every walk without one.
    pub(super) fn type_permissions(&self) -> Result<(), Error> {
        let types = &self.module.types.structural_types;
        match self.shared {
            Some((_, permissions, _)) => checked_type_permissions(permissions, types),
            None => validate_type_permissions(types),
        }
    }

    /// Module-wide sorted `(machine_id, row_index)` table for
    /// `module.proofs.assembly_linear_disposals` (empty slice when none exist).
    pub(super) fn assembly_disposals(&self) -> &'s [(semantic_vocabulary::MachineId, usize)] {
        match self.analyses {
            Some(analyses) => analyses.assembly_disposals(),
            None => &[],
        }
    }

    /// Module-wide claim catalogue initialized at most once per `ModuleAnalyses`.
    pub(super) fn claim_catalogue(
        &self,
    ) -> Result<Option<&'s claims::SharedClaimCatalogue>, Error> {
        let Some((_, _, slot)) = self.shared else {
            return Ok(None);
        };
        match slot
            .get_or_init(|| claims::SharedClaimCatalogue::new(&self.module.types.structural_types))
        {
            Ok(catalogue) => Ok(Some(catalogue)),
            Err(error) => Err(error.clone()),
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

    /// Plan storage and logical claim transport in one ownership walk. If the
    /// combined walk refuses (for example on an unavailable place that `plan`
    /// records without returning early), fall back to `plan` with `claims: None`
    /// so later claim publication reports the original refusal site and order.
    pub fn plan_with_claims(&self) -> Result<Plan, Error> {
        match self.walk(false, None, Some(claims::Mode::Publish)) {
            Ok(walked) => Ok(walked.plan),
            Err(_) => self.plan(),
        }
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

fn cleanup_actions_agree(
    actual: &TerminalAffineCleanupAction,
    expected: &TerminalAffineCleanupAction,
) -> bool {
    match (actual, expected) {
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
    }
}

pub(super) fn verify_schedule(machine: &TerminalMachine, plan: Plan) -> Result<Plan, Error> {
    for block in &machine.blocks {
        for (edge, actions) in block.terminator.cleanup_rosters() {
            let mut expected = plan
                .cleanup
                .binary_search_by_key(&edge, |(edge, _)| *edge)
                .ok()
                .map(|position| plan.cleanup[position].1.as_slice())
                .unwrap_or(&[])
                .iter();
            let mut agrees = true;
            for action in actions {
                let root = action.place();
                if machine
                    .structural_places
                    .get(index(root.get())?)
                    .is_none_or(|place| place.id != root)
                {
                    return Err(Error::malformed("cleanup root is outside the machine"));
                }
                // Retirement can end a copyable binding. Whole-root discard
                // consumes an affine obligation from the schedule below.
                if !plan.affine_roots.contains(root)
                    && (!matches!(action, TerminalAffineCleanupAction::RetireHome(_))
                        || !plan.copyable_owned_roots.contains(root))
                {
                    return Err(Error::malformed(
                        "disposal of storage the affine schedule does not own",
                    )
                    .at(Site::Edge(edge)));
                }
                // Validate all roots on this edge before reporting a mismatch.
                if agrees && plan.scheduled_roots.contains(root) {
                    agrees = expected
                        .next()
                        .is_some_and(|planned| cleanup_actions_agree(action, planned));
                }
            }
            if !agrees || expected.next().is_some() {
                return Err(Error::malformed(
                    "normal edge affine disposal differs from its canonical schedule",
                ));
            }
        }
    }
    Ok(plan)
}
