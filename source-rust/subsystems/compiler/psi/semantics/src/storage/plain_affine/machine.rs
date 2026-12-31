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

pub(super) enum AffineRows<'a> {
    Wave(crate::DescriptorRowView<'a>),
    Local(crate::DescriptorRows<'a>),
}
impl AffineRows<'_> {
    pub(super) fn view(&self) -> crate::DescriptorRowView<'_> {
        match self {
            Self::Wave(view) => *view,
            Self::Local(rows) => rows.view(),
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
    pub(super) body: BodyView<'s>,
    pub(super) module_bodies: ModuleBodies<'s>,
    /// The bundle that builds this machine's closure, or `None` when the walk
    /// builds its own (`terminal_borrowed_storage_graph_from`).
    pub(super) analyses: Option<&'s crate::module_analyses::ModuleAnalyses<'s>>,
    reference_history: Option<&'s crate::reference_ends::ReferenceHistory<'s>>,
    wave: Option<&'s crate::module_analyses::AffineWave<'s>>,
    pub(super) graph: std::cell::OnceCell<
        Result<AffineRows<'s>, crate::descriptor_results::DescriptorGraphError>,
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
    /// Used without `shared` or when slab-backed walks construct slab fences.
    pub(super) fences: Option<fences::CallFences<'s>>,
}

impl<'s> MachineAffine<'s> {
    pub(crate) fn in_wave(mut self, wave: &'s crate::module_analyses::AffineWave<'s>) -> Self {
        self.wave = Some(wave);
        self
    }

    pub fn with_reference_history(
        mut self,
        history: Option<&'s crate::reference_ends::ReferenceHistory<'s>>,
    ) -> Self {
        self.reference_history = history;
        self
    }

    pub(super) fn shared_dispositions(&self) -> Option<&'s permissions::SharedDispositions> {
        self.analyses.map(|analyses| analyses.shared_dispositions())
    }

    pub(super) fn domain_allows_whole_restoration(&self) -> Option<&'s [bool]> {
        self.analyses
            .map(|analyses| analyses.domain_allows_whole_restoration())
    }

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
        let machine = module_machine(module, identity)?;
        Ok(Self {
            module,
            machine,
            body: BodyView::Blocks(&machine.blocks),
            module_bodies: ModuleBodies::Blocks,
            analyses: None,
            nominal_calls: &[],
            reference_history: None,
            wave: None,
            graph: std::cell::OnceCell::new(),
            type_index: MachineTypeIndex::Owned(std::cell::OnceCell::new()),
            shared: None,
            fences: Some(fences::CallFences::new(module)),
        })
    }

    /// Slab-backed twin of [`Self::new`] reading all machine bodies from
    /// `(slab, spans)` without accessing `TerminalMachine::blocks`.
    pub fn new_slab(
        module: &'s terminal_psi::TerminalModule,
        identity: semantic_vocabulary::MachineId,
        slab: &'s WaveBodySlab,
        spans: &'s [MachineBodySpan],
    ) -> Result<Self, Error> {
        let slot = index(identity.get())?;
        let machine = module_machine(module, identity)?;
        let &span = spans.get(slot).ok_or(Error::malformed(
            "a window's machine is outside its wave body slab",
        ))?;
        Ok(Self {
            module,
            machine,
            body: BodyView::Slab { slab, span },
            module_bodies: ModuleBodies::Slab { slab, spans },
            analyses: None,
            nominal_calls: &[],
            reference_history: None,
            wave: None,
            graph: std::cell::OnceCell::new(),
            type_index: MachineTypeIndex::Owned(std::cell::OnceCell::new()),
            shared: None,
            fences: Some(fences::CallFences::new_slab(module, slab, spans)),
        })
    }

    /// The walks of `identity` over the bundle's module (`ModuleAnalyses::affine`).
    pub(crate) fn from_analyses(
        analyses: &'s crate::module_analyses::ModuleAnalyses<'_>,
        identity: semantic_vocabulary::MachineId,
    ) -> Result<Self, Error> {
        let module = analyses.module();
        let machine = module_machine(module, identity)?;
        Ok(Self {
            module,
            machine,
            body: BodyView::Blocks(&machine.blocks),
            module_bodies: ModuleBodies::Blocks,
            analyses: Some(analyses),
            nominal_calls: analyses.nominal_calls,
            reference_history: None,
            wave: None,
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

    /// Slab-backed twin of [`Self::from_analyses`] reusing the bundle's
    /// prebuilt type index, permissions, and claim catalogue while reading
    /// bodies directly from `(slab, spans)`.
    pub fn from_analyses_slab(
        analyses: &'s crate::module_analyses::ModuleAnalyses<'_>,
        identity: semantic_vocabulary::MachineId,
        slab: &'s WaveBodySlab,
        spans: &'s [MachineBodySpan],
    ) -> Result<Self, Error> {
        let module = analyses.module();
        let slot = index(identity.get())?;
        let machine = module_machine(module, identity)?;
        let &span = spans.get(slot).ok_or(Error::malformed(
            "a window's machine is outside its wave body slab",
        ))?;
        Ok(Self {
            module,
            machine,
            body: BodyView::Slab { slab, span },
            module_bodies: ModuleBodies::Slab { slab, spans },
            analyses: Some(analyses),
            nominal_calls: analyses.nominal_calls,
            reference_history: None,
            wave: None,
            graph: std::cell::OnceCell::new(),
            type_index: MachineTypeIndex::Borrowed(analyses.types()),
            shared: Some((
                &analyses.fences,
                &analyses.type_permissions,
                &analyses.claim_catalogue,
            )),
            fences: Some(fences::CallFences::new_slab(module, slab, spans)),
        })
    }

    /// Rebinds this machine walk to read bodies directly from `(slab, spans)`.
    pub fn with_body_slab(
        mut self,
        slab: &'s WaveBodySlab,
        spans: &'s [MachineBodySpan],
    ) -> Result<Self, Error> {
        let slot = index(self.machine.id.get())?;
        let &span = spans.get(slot).ok_or(Error::malformed(
            "a window's machine is outside its wave body slab",
        ))?;
        self.body = BodyView::Slab { slab, span };
        self.module_bodies = ModuleBodies::Slab { slab, spans };
        self.fences = Some(fences::CallFences::new_slab(self.module, slab, spans));
        Ok(self)
    }

    pub(super) fn type_index(&self) -> &crate::descriptor_lifetimes::StructuralTypeIndex<'s> {
        self.type_index.get(&self.module.types.structural_types)
    }

    /// The walk's slab-backed fences when present, else the bundle's shared
    /// fences, else this standalone walk's own fences.
    pub(super) fn fences(&self) -> &fences::CallFences<'s> {
        if let Some(fences) = self.fences.as_ref() {
            return fences;
        }
        match self.shared {
            Some((fences, _, _)) => fences,
            None => unreachable!("standalone MachineAffine initializes its own CallFences"),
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
        match self.graph.get_or_init(|| {
            if let Some(view) = self.wave.and_then(|wave| wave.view(self.machine.id)) {
                return Ok(AffineRows::Wave(view));
            }
            match self.module_bodies {
                ModuleBodies::Slab { slab, spans } => {
                    body_view::adapt_borrowed_storage_closure_slab(
                        self.module,
                        [self.machine.id],
                        slab,
                        spans,
                        &[],
                        crate::descriptor_results::GenericCallInputs {
                            nominal: self.nominal_calls,
                            scoped: None,
                        },
                    )
                    .map(crate::module_analyses::DescriptorRows::Owned)
                }
                ModuleBodies::Blocks => match self.analyses {
                    Some(analyses) => analyses.descriptor_closure(
                        crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                        [self.machine.id],
                    ),
                    None => crate::descriptor_results::terminal_borrowed_storage_graph_from(
                        self.module,
                        [self.machine.id],
                        &[],
                    )
                    .map(crate::module_analyses::DescriptorRows::Owned),
                },
            }
            .map(AffineRows::Local)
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
        match self.analyses {
            Some(analyses) => analyses
                .analysis_for_view(
                    crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                    graph,
                )
                .with_reference_history(self.reference_history),
            None => crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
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
        self.walk_with_publication(bound_output, reference_candidates, claim_mode, false)
    }

    fn walk_with_publication(
        &self,
        bound_output: bool,
        reference_candidates: Option<&crate::reference_ends::Candidates>,
        claim_mode: Option<claims::Mode>,
        warm_write_frame: bool,
    ) -> Result<Walked, Error> {
        super::walk::walk_with_publication(
            self.machine,
            &self.module.types.structural_types,
            bound_output,
            Some(self),
            reference_candidates,
            claim_mode,
            warm_write_frame,
        )
        .map_err(|error| {
            if matches!(error, Error::Unconsumed { .. })
                && let Some(moved) = transferred_inputs::transferred_input_at_body(
                    self.module,
                    self.machine,
                    self.body,
                    None,
                )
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
        self.general_machine_plan(true, false)
    }

    fn general_machine_plan(
        &self,
        with_claims: bool,
        warm_write_frame: bool,
    ) -> Result<Plan, Error> {
        if with_claims
            && let Ok(walked) = self.walk_with_publication(
                false,
                None,
                Some(claims::Mode::Publish),
                warm_write_frame,
            )
        {
            return Ok(walked.plan);
        }
        self.walk_with_publication(false, None, None, warm_write_frame)
            .map(|walked| walked.plan)
    }

    /// Stage 05 can prepare frame summaries while the exact ownership
    /// closure is warm. Publication still performs its own row admission,
    /// provider overrides and diagnostic ordering after convergence.
    pub fn plan_for_publication(&self, with_claims: bool) -> Result<Plan, Error> {
        self.general_machine_plan(with_claims, true)
    }

    pub(super) fn tile_summary(&self) -> Option<&crate::module_analyses::MachineSummary> {
        let analyses = self.analyses?;
        analyses.tile_summary(analyses.machine_slots().slot(self.machine.id)?)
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
        self.body.has_owned_cleanup()
    }

    /// The receiving checker reconstructs both the exact backing and its schedule.
    pub fn verify(&self) -> Result<Plan, Error> {
        verify_schedule(
            self.machine,
            self.body,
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
            Err(error) if owned_cleanup => {
                // When Stage 05 deferred claim installation on a machine with
                // unavailable storage, surface the ownership error from the
                // claimless walk instead of masking it as missing claim rows.
                match self.analyze(true, None, None) {
                    Ok(plain) if !plain.unavailable.is_empty() => {
                        let unavailable = plain.unavailable[0].clone();
                        return Ok((
                            verify_schedule(self.machine, self.body, plain)?,
                            Err(Error::Unavailable(unavailable)),
                        ));
                    }
                    Err(Error::Unavailable(moved)) => return Err(Error::Unavailable(moved)),
                    _ => return Err(error),
                }
            }
            Err(error) => {
                let plain = self.verify()?;
                let claims = match plain.unavailable.first() {
                    Some(unavailable) => Err(Error::Unavailable(unavailable.clone())),
                    None => Err(error),
                };
                return Ok((plain, claims));
            }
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
        Ok((verify_schedule(self.machine, self.body, plan)?, claims))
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

pub(super) fn verify_schedule(
    machine: &TerminalMachine,
    body: BodyView<'_>,
    plan: Plan,
) -> Result<Plan, Error> {
    for block_slot in 0..body.block_count() {
        if let Some((_, term_row)) = body.slab_term_row(block_slot) {
            let Some(zero_cleanup) = body_view::term_row_has_zero_cleanup(term_row) else {
                return Err(Error::malformed("corrupt wave slab terminator tag"));
            };
            if plan.cleanup.is_empty() && zero_cleanup {
                continue;
            }
        }
        let term = body.term_ref_at(block_slot)?;
        for (edge, actions) in term.cleanup_rosters() {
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
                if !machine
                    .structural_places
                    .get(index(root.get())?)
                    .is_some_and(|place| !(place.id != root))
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

#[test]
fn only_publication_warms_an_existing_graph_on_an_early_exit() {
    use crate::module_analyses::{ModuleAnalyses, tests::machine};
    let root = machine(1, Vec::new());
    let id = root.id;
    let mut module = terminal_psi::TerminalModule::for_entry(id);
    module.machines = vec![root];
    let analyses = ModuleAnalyses::new_for_storage(&module, false).unwrap();
    let walks = analyses.affine(id).unwrap();
    walks.graph().unwrap();
    let warmed = || {
        analyses
            .borrowed_storage_summaries()
            .and_then(|rows| rows.precise_write_frame(id))
            .is_some()
    };
    walks.plan().unwrap();
    assert!(!warmed());
    walks.plan_for_publication(false).unwrap();
    assert!(warmed());
}
