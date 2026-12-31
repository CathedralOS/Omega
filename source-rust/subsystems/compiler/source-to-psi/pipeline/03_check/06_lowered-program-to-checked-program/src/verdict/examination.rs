// Runs pre-checks, owned cleanup, affine verification, proof discharge, ceiling/synchronization checks, and final `RouteVerdict` assembly for a single closure.

use semantic_vocabulary::{MachineId, ObligationId};
use terminal_check_tables::RootPurpose;
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::program::{Elaboration, SourceOrigin};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason, UnprovedCause};
use terminal_semantics::synchronization::ProgressScope;

use super::accepted::accept_proof_callables;
use super::affine::{check_affine, no_shared_analyses};
use super::diagnostics::{
    ConflictingUse, ConsumptionSite, ObligationSource, Roster, UnestablishedUse,
    UnprovedObligation, conflict_statement, exceeded_reach, fall_back_or_defect, site_of,
    source_of, without_restated_clauses,
};
use super::witnesses::Unsupported;
use super::{AcceptedClosure, AppliedContracts, RouteVerdict};
use crate::{Discharge, describe, refusal};

/// A lowered and proof-checked closure before building its verdict.
pub(super) struct Examined {
    pub(super) elaboration: Elaboration,
    opaque_storage: terminal_psi::OpaqueStorageShapes, // Hidden during checking so `Carry` and proof checking see opaque shapes; restored right before returning `RouteVerdict::Accepted`.
    pub(super) discharged: Discharge,
    /// Uses of owned storage after move or consumption, found by the affine
    /// check before proof checking.
    affine_unestablished: Vec<UnestablishedUse>, // Preserved alongside early proof refusals so use-after-move errors are not masked.
    pub(super) pending_prelude: Option<crate::publication::prelude_reuse::PendingPrelude>,
    pub(super) reusable_analyses: Option<terminal_semantics::ReusableModuleAnalyses>,
}

/// Optional retention, pass-one reuse, prelude reuse, and proof-work settings for [`examine`].
pub(super) struct ExamineOptions<'a> {
    pub(super) retention: crate::discharge::DischargeRetention,
    pub(super) pass_one_reuse: crate::PassOneDischargeReuse<'a>,
    /// When `Some`, preserves lowered `MachineTables` columns during Pass 1
    /// (clearing only `knowledge`/`propositions`) and records any non-empty
    /// pre-discharge `forwarded_suppliers` lengths so Pass 2 restores lowered
    /// tables in-place with zero `MachineTables` clones.
    pub(super) capture_lowered_forwarded_suppliers: Option<&'a mut Vec<(MachineId, usize)>>,
    pub(super) proof_session: Option<&'a crate::ProofSession>,
    pub(super) verified_prelude: Option<crate::publication::VerifiedPreludeRequest<'a>>,
    pub(super) policy: crate::ProofWorkPolicy,
    pub(super) retained_analyses:
        Option<(terminal_semantics::ReusableModuleAnalyses, Box<[usize]>)>,
}

impl Default for ExamineOptions<'_> {
    fn default() -> Self {
        Self {
            retention: crate::discharge::DischargeRetention::RetainAll,
            pass_one_reuse: crate::PassOneDischargeReuse::None,
            capture_lowered_forwarded_suppliers: None,
            proof_session: None,
            verified_prelude: None,
            policy: crate::ProofWorkPolicy::default(),
            retained_analyses: None,
        }
    }
}

/// Runs the affine check and proof checker on one closure. Returns `Err`
/// with an early verdict when elaboration failed, generic machines remain,
/// or proof checking fails outright. `carried` lists specialized machines
/// whose generic check form is already proved (`discharge_carrying`).
///
/// Appends any additional unsupported machines to `further` in machine order.
pub(super) fn examine(
    elaborated: Checked<Elaboration>,
    carried: &[crate::Carried<'_>],
    laws: &[crate::laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    options: ExamineOptions<'_>,
    activity: &mut crate::ProofSearchActivity,
    further: &mut Vec<Refusal>,
) -> Result<Examined, Checked<RouteVerdict>> {
    let ExamineOptions {
        retention,
        pass_one_reuse,
        capture_lowered_forwarded_suppliers,
        proof_session,
        verified_prelude,
        policy,
        retained_analyses,
    } = options;
    let mut elaboration = match elaborated {
        Ok(elaboration) => elaboration,
        Err(refused) => return Err(fall_back_or_defect(refused)),
    };
    // Include the portable requests in the module before checking and
    // computing optimization commitments. Attribution stays source-local.
    if !elaboration.calling_policy_requests.is_empty() {
        elaboration.module.interfaces.calling_policy_requests = elaboration
            .calling_policy_requests
            .iter()
            .map(|row| row.request.clone())
            .collect();
    }
    let opaque_storage = elaboration
        .module
        .take_opaque_storage_shapes()
        .map_err(|reason| {
            Err(refusal(
                RefusalReason::ForeignIdentity,
                MachineId::new(1).expect("1 is nonzero"),
                Construct::Machine,
                reason,
            ))
        })?;
    // Only the optimizer may attest that declarations and unedited bodies
    // belong to this accepted closure. Ad hoc reuse still runs every check.
    let edited = match &pass_one_reuse {
        crate::PassOneDischargeReuse::Reuse(reuse) => reuse
            .edited_bodies
            .as_deref()
            .filter(|flags| flags.len() == elaboration.module.machines.len()),
        crate::PassOneDischargeReuse::None | crate::PassOneDischargeReuse::Capture(_) => None,
    };
    // Diagnose a bad reference recast before descriptor analysis reports a downstream use.
    let has_target_sum = elaboration.module.types.structural_types.iter().any(|row| {
        matches!(
            row.shape,
            terminal_psi::StructuralTypeShape::TargetSum { .. }
        )
    });
    if has_target_sum {
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &elaboration.module.types.structural_types,
        );
        let layout_properties = terminal_semantics::StructuralLayoutProperties::precompute(
            &elaboration.module,
            &type_index,
        );
        for (slot, machine) in elaboration.module.machines.iter().enumerate() {
            if edited.is_some_and(|flags| !flags[slot]) {
                continue;
            }
            for operation in machine.blocks.iter().flat_map(|block| &block.operations) {
                let terminal_psi::OperationKind::EstablishReference {
                    storage: Some(storage),
                    ..
                } = &operation.kind
                else {
                    continue;
                };
                let Some(result) = operation.result.as_structural() else {
                    continue;
                };
                let reference = result.structural_type;
                let Some(terminal_psi::StructuralTypeShape::Reference { referent, .. }) =
                    type_index.find(reference).map(|row| &row.shape)
                else {
                    continue;
                };
                if type_index.find(*referent).is_some_and(|row| {
                    matches!(
                        row.shape,
                        terminal_psi::StructuralTypeShape::TargetSum { .. }
                    )
                }) {
                    terminal_semantics::validate_reference_view_target_with_properties(
                        &elaboration.module,
                        &type_index,
                        &layout_properties,
                        reference,
                        storage.stored_scalar,
                    )
                    .map_err(|error| {
                        use terminal_semantics::ReferenceViewTargetError;
                        let reason = match error {
                            ReferenceViewTargetError::MissingDeclaration => {
                                RefusalReason::ForeignIdentity
                            }
                            ReferenceViewTargetError::UnestablishedValidity => {
                                RefusalReason::Violation
                            }
                        };
                        fall_back_or_defect(Roster::of(&elaboration).locate(refusal(
                            reason,
                            machine.id,
                            Construct::Operation(operation.id),
                            error.detail(),
                        )))
                    })?;
                }
            }
        }
    }
    // Generic machines are checked as their own check forms
    // (`judge_compilation`). A closure arriving here with unseparated templates
    // violates the stage 05 -> 06 handoff contract.
    if !elaboration.generic_templates.is_empty() {
        let first = MachineId::new(1).expect("1 is nonzero");
        return Err(Err(refusal(
            RefusalReason::ForeignIdentity,
            first,
            Construct::Machine,
            "machine generic machines not judged as their own check forms",
        )));
    }
    // Implementation rows must likewise be separated into refinement proofs
    // before entering `examine`.
    if !elaboration.conformance_witnesses.is_empty() {
        let first = MachineId::new(1).expect("1 is nonzero");
        return Err(Err(refusal(
            RefusalReason::ForeignIdentity,
            first,
            Construct::Machine,
            "implementation rows without their refinement witnesses",
        )));
    }
    let monitor = crate::reports::slow_check::ClosureMonitor::start(&elaboration);
    let _phase = monitor.handle().phase("pre_checks");
    if edited.is_none() {
        crate::generic_storage::declared(&elaboration).map_err(fall_back_or_defect)?;
    }
    // Both validators read actual call sites and cross-machine declarations.
    if !edited.is_some_and(|flags| flags.iter().all(|changed| !changed)) {
        crate::nominal_calls::validate(&elaboration).map_err(fall_back_or_defect)?;
        crate::static_reach::validate(&elaboration).map_err(fall_back_or_defect)?;
        crate::effects::secret_flow::validate(&elaboration).map_err(fall_back_or_defect)?;

        // These local walks consume blocks. Keep every header addressable for
        // cleanup target lookup, and leave hardware entries intact because GS
        // validation also starts from their entry regime. On refusal the whole
        // elaboration is discarded.
        let mut accepted_blocks = Vec::new();
        if let Some(flags) = edited {
            accepted_blocks.reserve(flags.len());
            for (slot, machine) in elaboration.module.machines.iter_mut().enumerate() {
                if !flags[slot] && machine.hardware_entry().is_none() {
                    accepted_blocks.push((slot, std::mem::take(&mut machine.blocks)));
                }
            }
        }
        crate::effects::fx_control::validate(&elaboration).map_err(fall_back_or_defect)?;
        crate::effects::gs_regime::validate(&elaboration).map_err(fall_back_or_defect)?;
        drop(_phase);
        let _cleanup = monitor.handle().phase("owned_cleanup");
        crate::owned_cleanup::materialize(&mut elaboration).map_err(fall_back_or_defect)?;
        for (slot, blocks) in accepted_blocks {
            elaboration.module.machines[slot].blocks = blocks;
        }
    } else {
        drop(_phase);
    }
    let preserve_lowered_tables = capture_lowered_forwarded_suppliers.is_some();
    if let Some(forwarded_lens) = capture_lowered_forwarded_suppliers {
        // Every lowered `MachineTables` column other than `knowledge`,
        // `propositions`, and `forwarded_suppliers` stays immutable across
        // Pass 1 when `preserve_lowered_tables` is active. Record only the
        // pre-discharge `forwarded_suppliers` lengths (typically all zero)
        // instead of cloning all `MachineTables`.
        forwarded_lens.clear();
        for (machine_id, machine_tables) in elaboration.tables.machines.iter() {
            if !machine_tables.forwarded_suppliers.is_empty() {
                forwarded_lens.push((machine_id, machine_tables.forwarded_suppliers.len()));
            }
        }
    }
    let mut formation_refusals = Vec::new();
    let reuse_for_prepare = match &pass_one_reuse {
        crate::PassOneDischargeReuse::Reuse(reuse) => Some(*reuse),
        crate::PassOneDischargeReuse::None | crate::PassOneDischargeReuse::Capture(_) => None,
    };
    let prepared = match crate::prepare_discharge_collecting(
        &mut elaboration,
        laws,
        identities,
        reuse_for_prepare,
        retained_analyses,
        activity,
        &mut formation_refusals,
        monitor.handle(),
    ) {
        Ok(prepared) => prepared,
        Err(refused) => {
            let unavailable = elaboration.with_provisional_provider_candidates(
                |elaboration| -> Result<_, Checked<RouteVerdict>> {
                    let analyses = terminal_semantics::ModuleAnalyses::new(&elaboration.module)
                        .map(|analyses| analyses.with_nominal_calls(&elaboration.nominal_calls))
                        .map_err(|error| no_shared_analyses(elaboration, error))?;
                    let (unavailable, _) = check_affine(
                        elaboration,
                        &analyses,
                        None,
                        None,
                        further,
                        monitor.handle(),
                    )?;
                    Ok(unavailable)
                },
            )?;
            return Err(discharge_refusal(
                &elaboration,
                refused,
                formation_refusals,
                unavailable,
                further,
            ));
        }
    };
    let mut prelude_plan = verified_prelude.and_then(|prelude_context| {
        crate::publication::prelude_reuse::plan_closure_reuse(
            prelude_context,
            &elaboration,
            carried,
            laws,
            identities,
            retention,
            policy,
        )
    });
    // `prepare_discharge` made the last module edit before publishing rankings.
    // Stream affine verification and proof discharge in bounded machine waves
    // so `ModuleAnalyses`, `ModuleSummaries`, and reference-end candidate sets
    // stay bounded to one wave instead of accumulating across the whole module.
    let (affine_unestablished, finished, pending_prelude, reusable_analyses) = elaboration
        .with_provisional_provider_candidates(
            |elaboration| -> Result<_, Checked<RouteVerdict>> {
                let capture_prelude_affine = prelude_plan
                    .as_ref()
                    .is_some_and(|plan| plan.capture.is_some());
                let mut pass_one_reuse = pass_one_reuse;
                let streamed = match crate::finish_discharge_with_reuse(
                    crate::ElaborationView {
                        module: &elaboration.module,
                        sources: &elaboration.sources,
                        requirements: &elaboration.requirements,
                        nominal_calls: &elaboration.nominal_calls,
                        schemas: &elaboration.static_schemas,
                    },
                    &mut elaboration.tables,
                    prepared,
                    carried,
                    Some(crate::discharge::StreamedAffineContext {
                        names: &elaboration.names,
                        capture_prelude_affine,
                    }),
                    crate::discharge::DischargeExecutionContext {
                        retention,
                        pass_one_reuse: match &mut pass_one_reuse {
                            crate::PassOneDischargeReuse::None => {
                                crate::PassOneDischargeReuse::None
                            }
                            crate::PassOneDischargeReuse::Capture(slot) => {
                                crate::PassOneDischargeReuse::Capture(slot)
                            }
                            crate::PassOneDischargeReuse::Reuse(reuse) => {
                                crate::PassOneDischargeReuse::Reuse(reuse)
                            }
                        },
                        preserve_lowered_tables,
                        proof_session,
                        prelude_plan: prelude_plan.as_ref(),
                        activity,
                        monitor: monitor.handle(),
                    },
                ) {
                    Ok(outcome) => outcome,
                    Err(super::affine::AffineStreamFailure::NoSharedAnalyses(error)) => {
                        return Err(no_shared_analyses(elaboration, error));
                    }
                    Err(super::affine::AffineStreamFailure::ReferenceEndError(error)) => {
                        return Err(super::affine::locate_reference_end_error(
                            elaboration,
                            error,
                        ));
                    }
                    Err(super::affine::AffineStreamFailure::Refused(refused)) => {
                        return Err(fall_back_or_defect(Roster::of(elaboration).locate(refused)));
                    }
                    Err(super::affine::AffineStreamFailure::Decided(verdict)) => {
                        return Err(verdict);
                    }
                    Err(super::affine::AffineStreamFailure::Unsupported(rows)) => {
                        let mut unsupported = Unsupported::default();
                        for (machine, refused) in rows {
                            unsupported.note(machine, refused);
                        }
                        if let Some(first) = unsupported.verdict(Roster::of(elaboration), further) {
                            return Err(Ok(RouteVerdict::Unsupported(first)));
                        }
                        return Err(Err(refusal(
                            RefusalReason::ForeignIdentity,
                            MachineId::new(1).expect("one is nonzero"),
                            Construct::Machine,
                            "empty unsupported affine refusal list",
                        )));
                    }
                };
                let pending_prelude = if streamed.affine_unestablished.is_empty()
                    && streamed.discharge.is_ok()
                    && let Some(mut pending) = prelude_plan.take().and_then(|plan| plan.capture)
                    && let Some(captured_affine) = streamed.prelude_affine
                {
                    pending.affine = Some(captured_affine);
                    Some(pending)
                } else {
                    None
                };
                Ok((
                    streamed.affine_unestablished,
                    streamed.discharge,
                    pending_prelude,
                    streamed.reusable_analyses,
                ))
            },
        )?;
    match finished.and_then(|discharged| {
        let _phase = monitor.handle().phase("publish_rankings");
        crate::publish_rankings(&mut elaboration.module, &discharged.machines)?;
        Ok(discharged)
    }) {
        Ok(discharged) => Ok(Examined {
            elaboration,
            opaque_storage,
            discharged,
            affine_unestablished,
            pending_prelude,
            reusable_analyses,
        }),
        Err(refused) => Err(discharge_refusal(
            &elaboration,
            refused,
            Vec::new(),
            affine_unestablished,
            further,
        )),
    }
}

/// Proof checking can stop at a cast whose operand was already consumed.
/// Preserve the ownership check's located errors alongside the proof refusal,
/// and fold any additional contract formation refusals into the same verdict.
fn discharge_refusal(
    elaboration: &Elaboration,
    refused: Refusal,
    extra: Vec<Refusal>,
    unavailable: Vec<UnestablishedUse>,
    further: &mut Vec<Refusal>,
) -> Checked<RouteVerdict> {
    let mut verdict = located_discharge_refusal(elaboration, refused)?;
    for more in extra {
        match located_discharge_refusal(elaboration, more) {
            Ok(RouteVerdict::Rejected {
                violations: more_violations,
                unproved: more_unproved,
                unestablished: more_unestablished,
                conflicts: more_conflicts,
                exceeded: more_exceeded,
            }) => {
                if let RouteVerdict::Rejected {
                    violations,
                    unproved,
                    unestablished,
                    conflicts,
                    exceeded,
                } = &mut verdict
                {
                    violations.extend(more_violations);
                    unproved.extend(more_unproved);
                    unestablished.extend(more_unestablished);
                    conflicts.extend(more_conflicts);
                    exceeded.extend(more_exceeded);
                }
            }
            Ok(RouteVerdict::Unsupported(unsupported)) => further.push(unsupported),
            Ok(_) | Err(_) => {}
        }
    }
    if let RouteVerdict::Rejected { unestablished, .. } = &mut verdict {
        unestablished.extend(unavailable);
    }
    Ok(verdict)
}

/// Content replay can reject a published guarantee before machine verdicts
/// exist. Resolve its contract coordinate against this machine's minted row.
fn located_discharge_refusal(elaboration: &Elaboration, refused: Refusal) -> Checked<RouteVerdict> {
    if refused.reason == RefusalReason::Unproved(UnprovedCause::NoDerivation)
        && let terminal_check_tables::RefusalSite::Machine(machine, Construct::Obligation(id)) =
            refused.site
        && let Some(tables) = elaboration.tables.machines.get(machine)
        && let Some(row) = tables.obligations.get(id)
        && let ObligationKind::PublishedGuarantee { clause } = row.kind
        && let Some(guarantee) = elaboration
            .module
            .machine(machine)
            .and_then(|body| body.ensures.get(clause as usize))
        && guarantee.obligation == id
        && matches!(
            guarantee.proposition,
            semantic_vocabulary::Proposition::ContentConservation(_)
        )
    {
        let sources =
            terminal_check_tables::row(&elaboration.sources, machine, machine, Construct::Machine)?;
        let site = source_of(sources, machine, Construct::Obligation(id))?;
        return Ok(RouteVerdict::Rejected {
            violations: Vec::new(),
            unproved: vec![UnprovedObligation {
                machine,
                source: ObligationSource::Lowered(id),
                kind: row.kind,
                site,
                cause: UnprovedCause::NoDerivation,
                detail: std::sync::Arc::from(refused.detail),
                statement: std::sync::Arc::from(describe::unproved(
                    elaboration,
                    machine,
                    tables,
                    id,
                    row.kind,
                    site,
                )),
                consumed: None,
            }],
            unestablished: Vec::new(),
            conflicts: Vec::new(),
            exceeded: Vec::new(),
        });
    }
    fall_back_or_defect(Roster::of(elaboration).locate(refused))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum JudgmentSubject<'selection> {
    SelectedClosure(
        RootPurpose,
        &'selection [(semantic_vocabulary::BoundaryMachineId, MachineId)],
    ),
    GenericFormOrWitness,
}

/// Generated releases have no authored operation. Diagnose the originating
/// loan in that case, falling back to the enclosing machine declaration.
fn conflict_diagnostic_site(
    site: SourceOrigin,
    loan: Option<SourceOrigin>,
    declaration: Option<source_text::SourceSpan>,
) -> SourceOrigin {
    site.authored_span()
        .or_else(|| loan.and_then(SourceOrigin::authored_span))
        .or(declaration)
        .map_or(site, SourceOrigin::Authored)
}

/// Builds the verdict for an examined closure. Returns `Unsupported` on the
/// first unsupported proof check and records later ones in `further`.
pub(super) fn conclude(
    examined: Examined,
    applied: AppliedContracts,
    subject: JudgmentSubject<'_>,
    further: &mut Vec<Refusal>,
) -> Checked<RouteVerdict> {
    let Examined {
        mut elaboration,
        opaque_storage,
        mut discharged,
        affine_unestablished,
        pending_prelude: _,
        reusable_analyses: _,
    } = examined;
    let mut unsupported = Unsupported::default();
    let mut unproved = Vec::new();
    let mut unestablished = affine_unestablished;
    let mut conflicts = Vec::new();
    let requirements = crate::effects::ceilings::MachineIdLookup::new(&elaboration.requirements);
    // Scan verdicts once. Diagnostic rendering and condition interning must
    // still follow machine and obligation order, including on mixed failures.
    let machines = &discharged.machines;
    let discharged_ref = &discharged;
    let inspect = |slot: usize| {
        let machine = machines.identity_at(slot).expect("indexed machine");
        let result = &machines.as_slice()[slot];
        let verified_count = discharged_ref.verified_obligation_count(slot);
        let mut targets = Vec::new();
        let mut needs_diagnostics = false;
        if verified_count.is_none() {
            for (obligation, verdict) in result.verdicts.iter() {
                if let Ok(crate::Discharged::TargetCondition(condition)) = verdict {
                    targets.push((machine, obligation, condition));
                }
                needs_diagnostics |= verdict.is_err();
            }
        }
        if applied == AppliedContracts::OwnCheckForms && requirements.contains(machine) {
            return Ok((None, targets));
        }
        let tables = terminal_check_tables::row(
            &elaboration.tables.machines,
            machine,
            machine,
            Construct::Machine,
        )?;
        let sources = elaboration.sources.get(machine).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                "machine has no source correspondence",
            )
        })?;
        let verdicts_match_obligations = match verified_count {
            Some(count) => {
                result.verdicts.is_empty()
                    && usize::try_from(count).ok() == Some(tables.obligations.len())
            }
            None => result.verdicts.len() == tables.obligations.len(),
        };
        if !verdicts_match_obligations {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                "verdicts do not cover the machine's obligations one to one",
            ));
        }
        needs_diagnostics |= !result.conflicts.is_empty()
            || result.uses.iter().any(|used| used.verdict.is_err())
            || result.windows.iter().any(|window| window.verdict.is_err());
        Ok((
            needs_diagnostics.then_some((machine, result, tables, sources)),
            targets,
        ))
    };
    let mut targets_in_order = Vec::new();
    let parallel = worker_budget::current_workers() > 1 && machines.len() >= 256;
    let inspected = parallel.then(|| {
        use worker_budget::prelude::*;
        (0..machines.len())
            .into_par_iter()
            .map(inspect)
            .collect::<Vec<_>>()
    });
    let mut inspected = inspected.map(Vec::into_iter);
    for slot in 0..machines.len() {
        let (diagnostics, targets) = match &mut inspected {
            Some(rows) => rows.next().expect("one verdict scan per machine"),
            None => inspect(slot),
        }?;
        targets_in_order.extend(targets);
        let Some((machine, result, tables, sources)) = diagnostics else {
            continue;
        };
        for (obligation, verdict) in result.verdicts.iter() {
            let Err(refused) = verdict else {
                continue;
            };
            // Borrow conflicts are listed with their conflicting sites below.
            if refused.reason == RefusalReason::Conflict
                && result
                    .conflicts
                    .iter()
                    .any(|conflict| conflict.loan == obligation)
            {
                continue;
            }
            let RefusalReason::Unproved(cause) = refused.reason else {
                if refused.reason == RefusalReason::Unsupported {
                    unsupported.note(machine, refused.clone());
                    continue;
                }
                return fall_back_or_defect(Roster::of(&elaboration).locate(refused.clone()));
            };
            let concerns = Construct::Obligation(obligation);
            let row =
                terminal_check_tables::row(&tables.obligations, obligation, machine, concerns)?;
            let site = sources.obligations.row(obligation, machine, concerns)?;
            // The return edge identifies the failing path. The authored
            // equality identifies the exact claim to underline on that path.
            let claim_site = match row.kind {
                ObligationKind::NormalGuarantee { clause, .. }
                    if elaboration
                        .module
                        .machine(machine)
                        .and_then(|body| body.ensures.get(clause as usize))
                        .is_some_and(|row| {
                            matches!(
                                row.proposition,
                                semantic_vocabulary::Proposition::DeclarationIdentity(_)
                            )
                        }) =>
                {
                    elaboration
                        .names
                        .get(machine)
                        .and_then(|names| names.ensures.get(clause as usize))
                        .and_then(|text| text.source)
                        .map(SourceOrigin::Authored)
                }
                ObligationKind::Claim { .. }
                | ObligationKind::Loan { .. }
                | ObligationKind::RestorationWindow { .. }
                | ObligationKind::DomainDebt { .. }
                | ObligationKind::EstablishmentDebt { .. }
                | ObligationKind::ExecutableMembership { .. }
                | ObligationKind::IrrefutableCase { .. }
                | ObligationKind::IntegerWidthPositive { .. }
                | ObligationKind::RecordIndexCompatibility { .. }
                | ObligationKind::TheoremRequirement { .. }
                | ObligationKind::CallRequirement { .. }
                | ObligationKind::CollectionRequirement { .. }
                | ObligationKind::OperationSafety { .. }
                | ObligationKind::AssemblyInstructionContract { .. }
                | ObligationKind::DataDomain { .. }
                | ObligationKind::ArrivalInvariant { .. }
                | ObligationKind::NormalGuarantee { .. }
                | ObligationKind::PublishedGuarantee { .. }
                | ObligationKind::CrashCoverage { .. }
                | ObligationKind::WellFoundedness { .. }
                | ObligationKind::RankComparison { .. } => None,
            };
            let detail = match result
                .counterexamples
                .iter()
                .find(|(id, _)| *id == obligation)
            {
                Some((_, counterexample)) if cause == UnprovedCause::OrderCounterexample => {
                    format!(
                        "does not follow from the premises in scope (counterexample: {})",
                        describe::counterexample(
                            &elaboration,
                            machine,
                            tables,
                            row.kind,
                            site,
                            counterexample
                        )
                    )
                }
                _ => refused.detail.to_string(),
            };
            unproved.push(UnprovedObligation {
                machine,
                source: ObligationSource::Lowered(obligation),
                kind: row.kind,
                site: claim_site.unwrap_or(site),
                cause,
                detail: std::sync::Arc::from(detail),
                statement: std::sync::Arc::from(describe::unproved(
                    &elaboration,
                    machine,
                    tables,
                    obligation,
                    row.kind,
                    site,
                )),
                consumed: None,
            });
        }
        // Report each unclosed invariant window once, at the first consumption
        // point in program order where the clause is not re-proved ("the
        // failing consumption point"). Later points still have verdicts in
        // `MachineDischarge::windows`. Zero-init windows report with their use below.
        let mut reported: Vec<ObligationId> = Vec::new();
        for consumed in &result.windows {
            let Err(refused) = &consumed.verdict else {
                continue;
            };
            let cause = match refused.reason {
                RefusalReason::Unproved(_) if reported.contains(&consumed.opened_by) => continue,
                RefusalReason::Unproved(cause) => {
                    reported.push(consumed.opened_by);
                    cause
                }
                RefusalReason::Unestablished => continue,
                RefusalReason::Unsupported => {
                    unsupported.note(machine, refused.clone());
                    continue;
                }
                RefusalReason::NotConserved
                | RefusalReason::Conflict
                | RefusalReason::ConflictingLoan(_)
                | RefusalReason::Violation
                | RefusalReason::ExceededCeiling(_)
                | RefusalReason::ForeignIdentity => {
                    return fall_back_or_defect(Roster::of(&elaboration).locate(refused.clone()));
                }
            };
            let concerns = Construct::Obligation(consumed.opened_by);
            let row = terminal_check_tables::row(
                &tables.obligations,
                consumed.opened_by,
                machine,
                concerns,
            )?;
            let site = sources
                .obligations
                .row(consumed.opened_by, machine, concerns)?;
            unproved.push(UnprovedObligation {
                machine,
                source: ObligationSource::Lowered(consumed.opened_by),
                kind: row.kind,
                site,
                cause,
                detail: std::sync::Arc::from(refused.detail.as_ref()),
                statement: std::sync::Arc::from(describe::unproved(
                    &elaboration,
                    machine,
                    tables,
                    consumed.opened_by,
                    row.kind,
                    site,
                )),
                consumed: Some(ConsumptionSite {
                    at: consumed.at,
                    site: source_of(sources, machine, consumed.at)?,
                }),
            });
        }
        for conflict in &result.conflicts {
            let site = match conflict.at {
                Construct::Obligation(_) => {
                    sources
                        .obligations
                        .row(conflict.loan, machine, conflict.at)?
                }
                at @ Construct::Machine
                | at @ Construct::Block(_)
                | at @ Construct::Operation(_)
                | at @ Construct::Edge(_)
                | at @ Construct::Value(_)
                | at @ Construct::Place(_)
                | at @ Construct::Invocation(_) => source_of(sources, machine, at)?,
            };
            conflicts.push(ConflictingUse {
                machine,
                loan: Some(conflict.loan),
                conflict: conflict.conflict,
                site: conflict_diagnostic_site(
                    site,
                    sources.obligations.get(conflict.loan),
                    elaboration
                        .names
                        .get(machine)
                        .and_then(|names| names.declared),
                ),
                statement: std::sync::Arc::from(conflict_statement(
                    &elaboration,
                    machine,
                    tables,
                    site,
                    conflict,
                    &result.conflicts,
                )),
            });
        }
        for used in &result.uses {
            let Err(refused) = &used.verdict else {
                continue;
            };
            if refused.reason == RefusalReason::Unsupported {
                unsupported.note(machine, refused.clone());
                continue;
            }
            if refused.reason != RefusalReason::Unestablished {
                return fall_back_or_defect(Roster::of(&elaboration).locate(refused.clone()));
            }
            let declared = refused
                .obligation
                .map(|opening| {
                    sources
                        .obligations
                        .row(opening, machine, Construct::Obligation(opening))
                })
                .transpose()?;
            unestablished.push(UnestablishedUse {
                machine,
                at: used.at,
                site: Some(source_of(sources, machine, used.at)?),
                detail: std::sync::Arc::from(refused.detail.as_ref()),
                declared,
            });
        }
    }
    if let Some(first) = unsupported.verdict(Roster::of(&elaboration), further) {
        return Ok(RouteVerdict::Unsupported(first));
    }
    let mut exceeded = match crate::ceilings::judge(&elaboration) {
        Ok(found) => found
            .into_iter()
            .map(|excess| exceeded_reach(&elaboration, excess))
            .collect::<Checked<Vec<_>>>()?,
        Err(refused) => return fall_back_or_defect(Roster::of(&elaboration).locate(refused)),
    };
    exceeded.sort_by_key(|item| {
        item.site
            .and_then(|site| site.span())
            .map(|span| (0u8, span.source_id.0, span.span.start, span.span.end))
            .unwrap_or((1u8, 0, 0, 0))
    });
    let violations: Vec<super::RuleViolation> = elaboration
        .callback_bound_violations
        .iter()
        .map(|(machine, site, statement)| super::RuleViolation {
            machine: *machine,
            site: *site,
            statement: std::sync::Arc::from(statement.as_ref()),
        })
        .collect();
    if !violations.is_empty()
        || !unestablished.is_empty()
        || !conflicts.is_empty()
        || !exceeded.is_empty()
    {
        return Ok(RouteVerdict::Rejected {
            violations,
            unproved: without_restated_clauses(unproved),
            unestablished,
            conflicts,
            exceeded,
        });
    }
    let synchronization_failure = if let JudgmentSubject::SelectedClosure(purpose, providers) =
        subject
        && module_may_have_synchronization_failure(&elaboration.module)
    {
        elaboration.with_provisional_provider_candidates(|elaboration| {
            let module = &elaboration.module;
            let boundary = |slot| {
                use terminal_semantics::synchronization::TokenCall;
                let first = providers.partition_point(|(boundary, _)| *boundary < slot);
                if let Some((boundary, candidate)) = providers.get(first)
                    && *boundary == slot
                    && !providers
                        .get(first + 1)
                        .is_some_and(|(next, _)| *next == slot)
                {
                    return Some(TokenCall::Local(*candidate));
                }
                module
                    .boundary_machine(slot)
                    .and_then(|row| row.declaration.as_ref())
                    .is_some_and(|decl| {
                        decl.execution == terminal_psi::CheckedBoundaryExecution::Provider
                    })
                    .then_some(TokenCall::PendingProvider)
            };
            let entry = match module.entry {
                Some(terminal_psi::TargetMachineCallable::Machine(entry)) => Some(entry.into()),
                Some(terminal_psi::TargetMachineCallable::Boundary(_)) | None => None,
            };
            terminal_semantics::synchronization::token_wait_failure(
                module,
                entry,
                match purpose {
                    RootPurpose::Execution => ProgressScope::Executable,
                    RootPurpose::Inspection => ProgressScope::OpenInterface,
                },
                boundary,
            )
        })
    } else {
        None
    };
    if let Some(failure) = synchronization_failure {
        use terminal_semantics::synchronization::ProgressFailure;
        let machine = failure.machine;
        let at = Construct::Operation(failure.operation);
        match failure.cause {
            ProgressFailure::Deadlock
            | ProgressFailure::TokenCrash
            | ProgressFailure::TokenBackEdge
            | ProgressFailure::TokenEscape
            | ProgressFailure::TokenSuspend
            | ProgressFailure::MaskedWait => {
                let violation = refusal(
                    RefusalReason::Violation,
                    machine,
                    at,
                    failure.cause.detail(),
                );
                return fall_back_or_defect(Roster::of(&elaboration).locate(violation));
            }
            ProgressFailure::TokenAlias
            | ProgressFailure::UnknownCallback
            | ProgressFailure::Unproved
            | ProgressFailure::UnprovedExternal
            | ProgressFailure::UnprovedImport
            | ProgressFailure::UnprovedContinuation
            | ProgressFailure::LockOrderCycle
            | ProgressFailure::CircularCompletion
            | ProgressFailure::CapacityExhausted => {
                let sources =
                    terminal_check_tables::row(&elaboration.sources, machine, machine, at)?;
                let site = site_of(sources, at)
                    .or_else(|| site_of(sources, Construct::Machine))
                    .unwrap_or(SourceOrigin::Unpositioned(
                        terminal_check_tables::program::Unpositioned::SpanAbsent,
                    ));
                unproved.push(UnprovedObligation {
                    machine,
                    source: ObligationSource::SynchronizationProgress(failure.operation),
                    kind: ObligationKind::OperationSafety {
                        site: terminal_psi::ExecutionSite::Operation(failure.operation),
                    },
                    site,
                    cause: UnprovedCause::NoDerivation,
                    detail: failure.cause.detail().into(),
                    statement: "cannot prove synchronization progress".into(),
                    consumed: None,
                });
            }
        }
    }
    if !unproved.is_empty() {
        let mut violations = Vec::new();
        if let Err(refused) = crate::static_contracts::publish(&mut elaboration) {
            let located = Roster::of(&elaboration).locate(refused);
            match located.reason {
                RefusalReason::Violation | RefusalReason::Unproved(_) => {
                    let machine = match located.site {
                        terminal_check_tables::RefusalSite::Machine(machine, _) => machine,
                        terminal_check_tables::RefusalSite::Declaration(_)
                        | terminal_check_tables::RefusalSite::Program => {
                            MachineId::new(1).expect("nonzero machine id")
                        }
                    };
                    violations.push(super::diagnostics::RuleViolation {
                        machine,
                        site: located.source_span,
                        statement: std::sync::Arc::from(located.detail),
                    });
                }
                RefusalReason::Unsupported
                | RefusalReason::Unestablished
                | RefusalReason::NotConserved
                | RefusalReason::Conflict
                | RefusalReason::ConflictingLoan(_)
                | RefusalReason::ForeignIdentity
                | RefusalReason::ExceededCeiling(_) => further.push(located),
            }
        }
        // Classify after dropping restated clauses: a published clause fails as
        // `ReturnDoesNotEstablish` even when its return goal lacked a rule, so
        // keeping it would wrongly turn `Incomplete` into `Reject`.
        let unproved = without_restated_clauses(unproved);
        return Ok(
            if violations.is_empty() && unproved.iter().all(|entry| entry.cause.is_incomplete()) {
                RouteVerdict::Incomplete(unproved)
            } else {
                RouteVerdict::Rejected {
                    violations,
                    unproved,
                    unestablished: Vec::new(),
                    conflicts: Vec::new(),
                    exceeded: Vec::new(),
                }
            },
        );
    }
    if let Err(refused) = crate::external_providers::publish(&mut elaboration) {
        return fall_back_or_defect(refused);
    }
    if let Err(refused) = crate::static_contracts::publish(&mut elaboration) {
        return fall_back_or_defect(Roster::of(&elaboration).locate(refused));
    }
    let applications = &mut elaboration.module.scalars.scalar_applications;
    let mut pending = Vec::new();
    for (machine, obligation, condition) in targets_in_order {
        let owner = match condition.as_ref() {
            crate::TargetCondition::Predicate(condition) => {
                let terminal_psi::ScalarConditionSubject::Declaration(owner) = condition.subject
                else {
                    return fall_back_or_defect(refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Obligation(obligation),
                        "ground predicate lost its declaration owner",
                    ));
                };
                applications.conditions.insert_predicate(condition.clone());
                owner
            }
            crate::TargetCondition::Range(range) => {
                if let Err(detail) = range.retain(&mut applications.conditions) {
                    return fall_back_or_defect(refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Obligation(obligation),
                        detail,
                    ));
                }
                range.owner
            }
        };
        pending.push(owner);
    }
    let mut array_extent_conditions = Vec::new();
    // Skip rebuilding `ModuleAnalyses` across all machines when no fixed array
    // uses a target-dependent `ArrayExtent::Application`.
    let has_application_array_extent = !elaboration
        .module
        .scalars
        .scalar_applications
        .declarations()
        .is_empty()
        && elaboration
            .module
            .types
            .structural_types
            .iter()
            .any(|declaration| {
                matches!(
                    declaration.shape,
                    terminal_psi::StructuralTypeShape::FixedArray {
                        length: terminal_psi::ArrayExtent::Application(_),
                        ..
                    }
                )
            });
    let analyses = has_application_array_extent
        .then(|| {
            terminal_semantics::ModuleAnalyses::new(&elaboration.module)
                .map(|analyses| analyses.with_nominal_calls(&elaboration.nominal_calls))
                .ok()
        })
        .flatten();
    if has_application_array_extent {
        for machine in &elaboration.module.machines {
            let conditions = match &analyses {
                Some(analyses) => {
                    terminal_semantics::array_extent_literal_conditions_in(analyses, machine)
                }
                None => terminal_semantics::array_extent_literal_conditions(
                    &elaboration.module,
                    machine,
                ),
            };
            let machine_conditions = match conditions {
                Ok(conditions) => conditions,
                Err(detail) => {
                    return fall_back_or_defect(refusal(
                        RefusalReason::ForeignIdentity,
                        machine.id,
                        Construct::Machine,
                        detail,
                    ));
                }
            };
            for condition in machine_conditions {
                let terminal_psi::ScalarConditionSubject::Declaration(owner) = condition.subject
                else {
                    return fall_back_or_defect(refusal(
                        RefusalReason::ForeignIdentity,
                        machine.id,
                        Construct::Machine,
                        "array extent literal condition lost its declaration owner",
                    ));
                };
                array_extent_conditions.push((owner, condition));
            }
        }
    }
    drop(analyses);
    let applications = &mut elaboration.module.scalars.scalar_applications;
    for (owner, condition) in array_extent_conditions {
        if !applications.conditions.predicates().contains(&condition) {
            applications.conditions.insert_predicate(condition);
        }
        pending.push(owner);
    }
    pending.sort_unstable();
    pending.dedup();
    applications
        .proof_scope
        .pending_evaluation_conditions
        .insert_many(pending);
    if let Err(refused) = accept_proof_callables(&mut elaboration, &discharged) {
        return fall_back_or_defect(Roster::of(&elaboration).locate(refused));
    }
    // Only published closures carry operation proof seals. Generic check forms
    // and conformance proofs are never published (`publication/publication.rs`
    // keeps only their elaboration and proof results for advisories).
    let seals = if matches!(subject, JudgmentSubject::SelectedClosure(..))
        && elaboration.generic_binders.is_empty()
    {
        if !discharged.seals.is_empty() {
            std::mem::take(&mut discharged.seals)
        } else {
            match discharged.operation_seals(&elaboration) {
                Ok(seals) => seals,
                Err(refused) => {
                    return fall_back_or_defect(Roster::of(&elaboration).locate(refused));
                }
            }
        }
    } else {
        Vec::new()
    };
    let semantic_facts = if matches!(subject, JudgmentSubject::SelectedClosure(..))
        && elaboration.generic_binders.is_empty()
    {
        discharged.semantic_facts.take()
    } else {
        None
    };
    opaque_storage
        .restore(&mut elaboration.module)
        .map_err(|reason| {
            refusal(
                RefusalReason::ForeignIdentity,
                MachineId::new(1).expect("1 is nonzero"),
                Construct::Machine,
                reason,
            )
        })?;
    Ok(RouteVerdict::Accepted(std::sync::Arc::new(
        AcceptedClosure {
            elaboration,
            discharge: discharged,
            seals,
            optimization: None,
            semantic_facts,
        },
    )))
}

/// Conservative exact precheck matching `terminal_semantics::synchronization::token_wait_failure`.
/// Returns `false` only when the module has no synchronization token types, no
/// task types/boundaries, no owned-activation boundaries, no bundled
/// synchronization primitives, no interrupt registrations, no dynamic callable
/// invocations, valid dense machine IDs/entry, and well-formed overlapping
/// layout fields â€” in which case `token_wait_failure` is guaranteed `None`.
fn module_may_have_synchronization_failure(module: &terminal_psi::TerminalModule) -> bool {
    if !module
        .interfaces
        .installed_interrupt_registrations
        .is_empty()
    {
        return true;
    }
    if terminal_psi::OverlappingFields::from_applications(
        &module.layouts.target_layout_applications,
    )
    .is_err()
    {
        return true;
    }
    let machine_count = module.machines.len();
    if module
        .machines
        .iter()
        .enumerate()
        .any(|(slot, machine)| machine.id.get() as usize != slot + 1)
    {
        return true;
    }
    if let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry
        && (entry.get() as usize == 0 || entry.get() as usize > machine_count)
    {
        return true;
    }
    let has_token_or_task_type = module.types.structural_types.iter().any(|ty| {
        let Some(name) = module.identities.text(ty.declaration_identity) else {
            return false;
        };
        matches!(
            name,
            "toolchain::Guard"
                | "toolchain::ReleaseSeal"
                | "toolchain::Obligation"
                | "toolchain::Completion"
                | "toolchain::FulfillmentSeal"
                | "toolchain::ChannelSender"
                | "toolchain::CloseSeal"
                | "toolchain::ChannelReceiver"
                | "toolchain::ReceiverCloseSeal"
                | "toolchain::Channel"
                | "toolchain::Permit"
                | "toolchain::CapacitySeal"
                | "toolchain::InterruptMaskGuard"
        ) || name.contains("concurrency/task.omg::")
    });
    if has_token_or_task_type {
        return true;
    }
    let has_sync_boundary = module.interfaces.boundary_machines.iter().any(|boundary| {
        if matches!(
            boundary.declaration.as_ref().map(|decl| decl.execution),
            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(_))
        ) {
            return true;
        }
        if let Some(name) = module.identities.text(boundary.identity)
            && (name.starts_with("TaskRuntime::") || name.starts_with("TaskLifecycle::"))
        {
            return true;
        }
        if let Some(service_id) = boundary.owning_service
            && let Some(service) = module.service(service_id)
            && let Some(schema) = module
                .interfaces
                .service_schemas
                .iter()
                .find(|schema| schema.application == service.identity)
            && let Some(declaration) = module.identities.text(schema.declaration)
            && (declaration.contains("TaskRuntime") || declaration.contains("TaskLifecycle"))
        {
            return true;
        }
        false
    });
    if has_sync_boundary {
        return true;
    }
    module.machines.iter().any(|machine| {
        if let Some(decl) = &machine.declaration
            && let Some(identity) = module.identities.text(decl.machine.identity())
            && identity.contains("concurrency/synchronization.omg::")
        {
            return true;
        }
        machine
            .operations()
            .any(|operation| operation.kind.callable_invocation().is_some())
    })
}

#[cfg(test)]
mod refusal_tests {
    use super::*;

    #[test]
    fn implicit_release_conflicts_use_the_loan_before_the_declaration() {
        use source_text::{SourceId, SourceSpan, Span};
        use terminal_check_tables::program::Unpositioned;

        let span = |start| SourceSpan::new(SourceId(2), Span::new(start, start + 4));
        let declaration = span(1);
        let borrow = SourceOrigin::Authored(span(12));
        let operation = SourceOrigin::Authored(span(24));
        let release = SourceOrigin::Unpositioned(Unpositioned::ReferenceLastUse);

        for (site, loan, declared, expected) in [
            (operation, Some(borrow), Some(declaration), operation),
            (release, Some(borrow), Some(declaration), borrow),
            (
                release,
                Some(release),
                Some(declaration),
                SourceOrigin::Authored(declaration),
            ),
            (release, None, None, release),
        ] {
            assert_eq!(conflict_diagnostic_site(site, loan, declared), expected);
        }
    }

    #[test]
    fn wide_operation_batches_produce_the_same_ordered_seals_as_serial_checking() {
        use std::fmt::Write;
        let mut source =
            String::from("machine entry(base: u64) -> u64 { mutable total: u64 = base;\n");
        for increment in 1..=80 {
            writeln!(source, "total = (total % 1000u64) + {increment}u64;").unwrap();
        }
        source.push_str("total }");
        assert_ordered_seals(&source, 160, 1);
    }

    #[test]
    fn waves_preserve_ordered_seals_when_machines_share_a_borrowed_callee() {
        use std::fmt::Write;
        let mut source =
            String::from("machine input_length(bytes: @[u8]) -> u64 { bytes.length }\n");
        for increment in 1..=257 {
            writeln!(source, "machine offset_{increment}(bytes: @[u8]) -> u64 {{ (input_length(bytes) % 1000u64) + {increment}u64 }}").unwrap();
        }
        source.push_str("machine entry(input: @[u8]) -> u64 { mutable total: u64 = 0u64;\n");
        for increment in 1..=257 {
            writeln!(source, "total = offset_{increment}(input);").unwrap();
        }
        source.push_str("total }");
        assert_ordered_seals(&source, 514, 259);
    }

    fn assert_ordered_seals(source: &str, minimum_seals: usize, minimum_machines: usize) {
        let check = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let elaboration = crate::test_pipeline::lower_entry_with_core(source);
                    assert!(elaboration.module.machines.len() >= minimum_machines);
                    let mut snapshots = None;
                    let mut further = Vec::new();
                    let examined = examine(
                        Ok(elaboration),
                        &[],
                        &[],
                        None,
                        ExamineOptions {
                            retention: crate::discharge::DischargeRetention::ReleaseProofEvidence {
                                seal_operations: true,
                                advisories: crate::AdvisoryRequest::Discard,
                                fact_accounting: crate::FactAccountingMode::Disabled,
                            },
                            pass_one_reuse: crate::PassOneDischargeReuse::Capture(&mut snapshots),
                            ..ExamineOptions::default()
                        },
                        &mut crate::ProofSearchActivity::default(),
                        &mut further,
                    )
                    .expect("valid accumulator");
                    assert!(further.is_empty());
                    assert!(snapshots.is_some());
                    assert!(examined.discharged.all_machines_verdicts_ok());
                    assert!(examined.discharged.seals.is_empty());
                    let seals = snapshots.expect("captured snapshots").decode_seals();
                    let evidence = terminal_codec::EvidenceSeals::for_module(
                        &examined.elaboration.module,
                        seals.clone(),
                    )
                    .unwrap();
                    let bytes = terminal_codec::encode_operation_evidence(&evidence).unwrap();
                    (seals, bytes)
                })
        };
        let serial = check(1);
        assert!(serial.0.len() >= minimum_seals);
        assert_eq!(check(3), serial);
    }

    fn check_with_seals(
        elaboration: Elaboration,
        pass_one_reuse: crate::PassOneDischargeReuse<'_>,
    ) -> Examined {
        examine(
            Ok(elaboration),
            &[],
            &[],
            None,
            ExamineOptions {
                retention: crate::discharge::DischargeRetention::ReleaseProofEvidence {
                    seal_operations: true,
                    advisories: crate::AdvisoryRequest::Discard,
                    fact_accounting: crate::FactAccountingMode::Disabled,
                },
                pass_one_reuse,
                ..ExamineOptions::default()
            },
            &mut crate::ProofSearchActivity::default(),
            &mut Vec::new(),
        )
        .expect("well-formed addition")
    }

    #[test]
    fn pass_two_decodes_compressed_seals_in_machine_order() {
        use std::fmt::Write;
        let mut source = String::new();
        for increment in 1..=257 {
            writeln!(source, "machine offset_{increment}(base: u64) -> u64 {{ (base % 1000u64) + {increment}u64 }}").unwrap();
        }
        source.push_str("machine entry(base: u64) -> u64 { mutable total: u64 = base;\n");
        for increment in 1..=257 {
            writeln!(source, "total = offset_{increment}(total);").unwrap();
        }
        source.push_str("total }");
        let check = || {
            let mut captured = None;
            let first = check_with_seals(
                crate::test_pipeline::lower_entry_with_core(&source),
                crate::PassOneDischargeReuse::Capture(&mut captured),
            );
            let snapshots = captured.expect("captured snapshots");
            let compressed = snapshots.slots.iter().filter(|slot| {
                matches!(
                    &slot.seals,
                    Some(crate::discharge::PassOneMachineSeals::Compressed { count, .. }) if *count > 0
                )
            }).count();
            assert!(compressed >= 257);
            let expected = snapshots.decode_seals();
            let count = snapshots.slots.len();
            let reuse = crate::PassOneMachineReuse::build(
                snapshots,
                first.discharged,
                Vec::new(),
                None,
                &vec![false; count],
                vec![false; count],
            );
            assert!(
                reuse
                    .slots
                    .iter()
                    .filter(|slot| slot.pending.lock().unwrap().entry.is_some())
                    .count()
                    >= 257
            );
            let second = check_with_seals(
                crate::test_pipeline::lower_entry_with_core(&source),
                crate::PassOneDischargeReuse::Reuse(&reuse),
            );
            assert_eq!(second.discharged.seals, expected);
            assert!(
                reuse
                    .slots
                    .iter()
                    .all(|slot| slot.pending.lock().unwrap().entry.is_none())
            );
            let evidence = terminal_codec::EvidenceSeals::for_module(
                &second.elaboration.module,
                second.discharged.seals,
            )
            .unwrap();
            terminal_codec::encode_operation_evidence(&evidence).unwrap()
        };
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(check)
        };
        assert_eq!(run(1), run(16));
    }

    #[test]
    fn changed_body_cannot_inherit_a_proof_for_the_same_obligation_slot() {
        let lower = |amount: u64| {
            crate::test_pipeline::lower_entry_with_core(&format!(
                "machine entry(base: u64) -> u64 {{ (base % 1000u64) + {amount}u64 }}"
            ))
        };
        let mut captured = None;
        let first = check_with_seals(
            lower(1),
            crate::PassOneDischargeReuse::Capture(&mut captured),
        );
        let discharge = first.discharged;
        let snapshots = captured.expect("snapshots");
        assert!(discharge.seals.is_empty());
        assert!(!snapshots.decode_seals().is_empty());
        let count = discharge.machines.len();
        let reuse = crate::PassOneMachineReuse::build(
            snapshots,
            discharge,
            Vec::new(),
            None,
            &vec![true; count],
            vec![false; count],
        );
        let changed =
            check_with_seals(lower(u64::MAX), crate::PassOneDischargeReuse::Reuse(&reuse));
        assert!(changed.discharged.machines.values().any(|result|
            result.verdicts.values().any(|verdict| matches!(verdict, Err(refusal) if matches!(refusal.reason, RefusalReason::Unproved(_))))
        ));
    }

    fn minimal_elaboration() -> Elaboration {
        crate::test_pipeline::lower_entry_with_core("machine entry() {}")
    }

    #[test]
    fn unseparated_generic_templates_or_witnesses_refuse_as_foreign_identity() {
        let base = minimal_elaboration();
        let symbol = base
            .machines
            .values()
            .next()
            .copied()
            .unwrap_or_else(|| symbols::SymbolHandle::from_arena_index(0));

        let mut with_template = base.clone();
        with_template.generic_templates.push(symbol);
        let error = examine(
            Ok(with_template),
            &[],
            &[],
            None,
            ExamineOptions::default(),
            &mut crate::ProofSearchActivity::default(),
            &mut Vec::new(),
        )
        .err()
        .expect("unseparated generic template must stop examine")
        .expect_err("unseparated generic template is a handoff defect, not Unsupported");
        assert_eq!(error.reason, RefusalReason::ForeignIdentity);

        let mut with_witness = base;
        with_witness.conformance_witnesses.push(
            terminal_check_tables::program::ConformanceWitness {
                declaring_trait: symbol,
                requirement: symbol,
                implementation: symbol,
                value_arguments: Vec::new(),
            },
        );
        let error = examine(
            Ok(with_witness),
            &[],
            &[],
            None,
            ExamineOptions::default(),
            &mut crate::ProofSearchActivity::default(),
            &mut Vec::new(),
        )
        .err()
        .expect("unseparated conformance witness must stop examine")
        .expect_err("unseparated conformance witness is a handoff defect, not Unsupported");
        assert_eq!(error.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn compact_verified_obligation_count_accepts_exact_match_and_refuses_mismatch() {
        let source = "machine entry(value: u64) -> u64 \
            requires value < 100u64 \
            ensures result < 110u64 \
            { value + 10u64 }";
        let mut examined = examine(
            Ok(crate::test_pipeline::lower_entry_with_core(source)),
            &[],
            &[],
            None,
            ExamineOptions {
                retention: crate::discharge::DischargeRetention::ReleaseProofEvidence {
                    seal_operations: true,
                    advisories: crate::AdvisoryRequest::Discard,
                    fact_accounting: crate::FactAccountingMode::Disabled,
                },
                ..ExamineOptions::default()
            },
            &mut crate::ProofSearchActivity::default(),
            &mut Vec::new(),
        )
        .expect("valid machine examines");

        assert!(
            !examined.discharged.verified_obligation_counts.is_empty(),
            "all-Verified ReleaseProofEvidence machines must collapse verdicts"
        );
        let collapsed_slot = examined
            .discharged
            .verified_obligation_counts
            .iter()
            .position(|&count| count != crate::Discharge::UNCOLLAPSED_VERDICTS && count > 0)
            .expect("at least one non-empty machine collapsed");
        assert!(
            examined.discharged.machines.as_slice()[collapsed_slot]
                .verdicts
                .is_empty(),
            "collapsed machine must hold zero heap verdict rows"
        );

        // Tamper the compact obligation count: conclude MUST fail closed with ForeignIdentity.
        let original_count = examined.discharged.verified_obligation_counts[collapsed_slot];
        examined.discharged.verified_obligation_counts[collapsed_slot] = original_count + 1;
        let refused = conclude(
            examined,
            AppliedContracts::Undecided,
            JudgmentSubject::GenericFormOrWitness,
            &mut Vec::new(),
        )
        .expect_err("mismatched compact verified obligation count must refuse");
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    }
}
