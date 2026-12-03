//! Single-closure examination (affine check + discharge) and final verdict assembly.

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
    UnprovedObligation, conflict_statement, exceeded_reach, fall_back_or_defect, source_of,
    without_restated_clauses,
};
use super::witnesses::Unsupported;
use super::{AcceptedClosure, AppliedContracts, RouteVerdict};
use crate::{Discharge, describe, refusal};

/// A closure lowered and discharged, before its verdict is drawn.
pub(super) struct Examined {
    pub(super) elaboration: Elaboration,
    opaque_storage: terminal_psi::OpaqueStorageShapes,
    pub(super) discharged: Discharge,
    /// Uses of owned storage after its value was transferred or consumed,
    /// found by the affine check before anything is discharged.
    affine_unestablished: Vec<UnestablishedUse>,
}

/// Runs the affine check and the discharge on one closure. `Err` holds the
/// verdict when one is reached before every obligation has a verdict: an
/// elaboration refused, a closure that still lists generic machines, or a
/// discharge refused whole. `carried` are the machines of the closure stage
/// 04 generated from a generic machine whose check form is already
/// discharged (`discharge_carrying`).
///
/// `further` receives every machine refused as not supported after the one
/// the verdict names, in machine order.
pub(super) fn examine(
    elaborated: Checked<Elaboration>,
    carried: &[crate::Carried<'_>],
    laws: &[crate::laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    activity: &mut crate::ProofSearchActivity,
    further: &mut Vec<Refusal>,
) -> Result<Examined, Checked<RouteVerdict>> {
    let mut elaboration = match elaborated {
        Ok(elaboration) => elaboration,
        Err(refused) => return Err(fall_back_or_defect(refused)),
    };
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
    // Descriptor replay can report a downstream use before examining the
    // recast that failed to establish the tag. Diagnose the formation first.
    for machine in &elaboration.module.machines {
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
            let Some(terminal_psi::StructuralTypeShape::Reference { referent, .. }) = elaboration
                .module
                .structural_type(reference)
                .map(|row| &row.shape)
            else {
                continue;
            };
            if elaboration
                .module
                .structural_type(*referent)
                .is_some_and(|row| {
                    matches!(
                        row.shape,
                        terminal_psi::StructuralTypeShape::TargetSum { .. }
                    )
                })
            {
                terminal_semantics::validate_reference_view_target(
                    &elaboration.module,
                    reference,
                    storage.stored_scalar,
                )
                .map_err(|detail| {
                    fall_back_or_defect(Roster::of(&elaboration).locate(refusal(
                        RefusalReason::Unsupported,
                        machine.id,
                        Construct::Operation(operation.id),
                        detail,
                    )))
                })?;
            }
        }
    }
    // A compilation's generic machines are judged as their own check forms
    // (`judge_compilation`). A closure that still lists them was judged
    // without them, so it decides nothing.
    if !elaboration.generic_templates.is_empty() {
        let first = MachineId::new(1).expect("1 is nonzero");
        return Err(Ok(RouteVerdict::FallBack(refusal(
            RefusalReason::Unsupported,
            first,
            Construct::Machine,
            "machine generic machines not judged as their own check forms",
        ))));
    }
    // Likewise the rows of the subject's implementations, each judged as
    // its own refinement witness.
    if !elaboration.conformance_witnesses.is_empty() {
        let first = MachineId::new(1).expect("1 is nonzero");
        return Err(Ok(RouteVerdict::FallBack(refusal(
            RefusalReason::Unsupported,
            first,
            Construct::Machine,
            "implementation rows without their refinement witnesses",
        ))));
    }
    crate::generic_storage::declared(&elaboration).map_err(fall_back_or_defect)?;
    crate::nominal_calls::validate(&elaboration).map_err(fall_back_or_defect)?;
    crate::static_reach::validate(&elaboration).map_err(fall_back_or_defect)?;
    crate::owned_cleanup::materialize(&mut elaboration).map_err(fall_back_or_defect)?;
    let mut prepared = match crate::prepare_discharge(&mut elaboration, laws, identities, activity)
    {
        Ok(prepared) => prepared,
        Err(refused) => {
            let analyses = terminal_semantics::ModuleAnalyses::new(&elaboration.module)
                .map(|analyses| analyses.with_nominal_calls(&elaboration.nominal_calls))
                .map_err(|error| no_shared_analyses(&elaboration, error))?;
            let _ = check_affine(&elaboration, &analyses, further)?;
            return Err(fall_back_or_defect(
                Roster::of(&elaboration).locate(refused),
            ));
        }
    };
    // `prepare_discharge` made the last edit to the module before rankings are
    // published. Rebind the reusable analyses carried through inference so the
    // affine check and machine checks keep unaffected descriptor rows, call
    // fences, and callee summaries.
    let analyses = prepared
        .take_analyses(&elaboration.module, &elaboration.nominal_calls)
        .map_err(|error| no_shared_analyses(&elaboration, error))?;
    let (affine_unestablished, verified) = check_affine(&elaboration, &analyses, further)?;
    let finished = crate::finish_discharge(
        crate::ElaborationView {
            module: &elaboration.module,
            sources: &elaboration.sources,
            requirements: &elaboration.requirements,
            nominal_calls: &elaboration.nominal_calls,
            schemas: &elaboration.static_schemas,
            domain_sources: &elaboration.domain_sources,
        },
        &mut elaboration.tables,
        prepared,
        carried,
        Some(&verified),
        &analyses,
        activity,
    );
    drop(analyses);
    match finished.and_then(|discharged| {
        crate::publish_rankings(&mut elaboration.module, &discharged.machines)?;
        Ok(discharged)
    }) {
        Ok(discharged) => Ok(Examined {
            elaboration,
            opaque_storage,
            discharged,
            affine_unestablished,
        }),
        Err(refused) => Err(fall_back_or_defect(
            Roster::of(&elaboration).locate(refused),
        )),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum JudgmentSubject {
    SelectedClosure(RootPurpose),
    GenericFormOrWitness,
}

/// The verdict on an examined closure. A machine with an obligation the
/// checker cannot judge yet falls back; each later such machine is put in
/// `further` (`Unsupported`).
pub(super) fn conclude(
    examined: Examined,
    applied: AppliedContracts,
    subject: JudgmentSubject,
    further: &mut Vec<Refusal>,
) -> Checked<RouteVerdict> {
    let Examined {
        mut elaboration,
        opaque_storage,
        mut discharged,
        affine_unestablished,
    } = examined;
    let mut unsupported = Unsupported::default();
    let mut unproved = Vec::new();
    let mut unestablished = affine_unestablished;
    let mut conflicts = Vec::new();
    for (machine, result) in discharged.machines.iter() {
        if applied == AppliedContracts::OwnCheckForms && elaboration.requirements.contains(&machine)
        {
            continue;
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
        if result.verdicts.len() != tables.obligations.len() {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                "verdicts do not cover the machine's obligations one to one",
            ));
        }
        for (obligation, verdict) in result.verdicts.iter() {
            let Err(refused) = verdict else {
                continue;
            };
            // A loan's conflict is listed with what it conflicts with, below.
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
            let site =
                *terminal_check_tables::row(&sources.obligations, obligation, machine, concerns)?;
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
                _ => None,
            };
            let detail = match result
                .counterexamples
                .iter()
                .find(|(id, _)| *id == obligation)
            {
                Some((_, counterexample))
                    if refused
                        .detail
                        .starts_with("does not follow from the premises in scope") =>
                {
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
                _ => refused.detail.clone(),
            };
            unproved.push(UnprovedObligation {
                machine,
                source: ObligationSource::Lowered(obligation),
                kind: row.kind,
                site: claim_site.unwrap_or(site),
                cause,
                detail,
                statement: describe::unproved(
                    &elaboration,
                    machine,
                    tables,
                    obligation,
                    row.kind,
                    site,
                ),
                consumed: None,
            });
        }
        // An open window that a consumption point does not close, reported
        // once, at the first consumption point in program order where the
        // clause is not proved again: the specification's "the failing
        // consumption point". Every later one has its own verdict in
        // `MachineDischarge::windows` all the same. One a zero
        // establishment opened is reported with its use, below.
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
            let site = *terminal_check_tables::row(
                &sources.obligations,
                consumed.opened_by,
                machine,
                concerns,
            )?;
            unproved.push(UnprovedObligation {
                machine,
                source: ObligationSource::Lowered(consumed.opened_by),
                kind: row.kind,
                site,
                cause,
                detail: refused.detail.clone(),
                statement: describe::unproved(
                    &elaboration,
                    machine,
                    tables,
                    consumed.opened_by,
                    row.kind,
                    site,
                ),
                consumed: Some(ConsumptionSite {
                    at: consumed.at,
                    site: source_of(sources, machine, consumed.at)?,
                }),
            });
        }
        for conflict in &result.conflicts {
            let site = match conflict.at {
                Construct::Obligation(_) => *terminal_check_tables::row(
                    &sources.obligations,
                    conflict.loan,
                    machine,
                    conflict.at,
                )?,
                at => source_of(sources, machine, at)?,
            };
            conflicts.push(ConflictingUse {
                machine,
                loan: Some(conflict.loan),
                conflict: conflict.conflict,
                site,
                statement: conflict_statement(&elaboration, machine, tables, site, conflict),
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
            let mut declared = None;
            for consumed in &result.windows {
                if consumed.at == used.at
                    && matches!(&consumed.verdict, Err(open) if open.reason == RefusalReason::Unestablished)
                {
                    declared = Some(*terminal_check_tables::row(
                        &sources.obligations,
                        consumed.opened_by,
                        machine,
                        Construct::Obligation(consumed.opened_by),
                    )?);
                    break;
                }
            }
            unestablished.push(UnestablishedUse {
                machine,
                at: used.at,
                site: Some(source_of(sources, machine, used.at)?),
                detail: refused.detail.clone(),
                declared,
            });
        }
    }
    if let Some(first) = unsupported.verdict(Roster::of(&elaboration), further) {
        return Ok(RouteVerdict::FallBack(first));
    }
    let exceeded = match crate::ceilings::judge(&elaboration) {
        Ok(found) => found
            .into_iter()
            .map(|excess| exceeded_reach(&elaboration, excess))
            .collect::<Checked<Vec<_>>>()?,
        Err(refused) => return fall_back_or_defect(Roster::of(&elaboration).locate(refused)),
    };
    if !unestablished.is_empty() || !conflicts.is_empty() || !exceeded.is_empty() {
        return Ok(RouteVerdict::Rejected {
            formations: Vec::new(),
            violations: Vec::new(),
            unproved: without_restated_clauses(unproved),
            unestablished,
            conflicts,
            exceeded,
        });
    }
    if let JudgmentSubject::SelectedClosure(purpose) = subject
        && let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = elaboration.module.entry
        && let Some(failure) = terminal_semantics::synchronization::private_wait_failure(
            &elaboration.module,
            entry,
            match purpose {
                RootPurpose::Execution => ProgressScope::Executable,
                RootPurpose::Inspection => ProgressScope::OpenInterface,
            },
            |_| Some(terminal_semantics::synchronization::SelectedCall::PendingProvider),
        )
    {
        use terminal_semantics::synchronization::ProgressFailure;
        let machine = failure.machine;
        let at = Construct::Operation(failure.operation);
        match failure.cause {
            ProgressFailure::Deadlock => {
                let violation = refusal(
                    RefusalReason::Violation,
                    machine,
                    at,
                    &format!("synchronization deadlock: {}", failure.cause.detail()),
                );
                return fall_back_or_defect(Roster::of(&elaboration).locate(violation));
            }
            ProgressFailure::Unproved
            | ProgressFailure::UnprovedExternal
            | ProgressFailure::UnprovedImport
            | ProgressFailure::UnprovedContinuation
            | ProgressFailure::LockOrderCycle
            | ProgressFailure::CircularCompletion
            | ProgressFailure::CapacityExhausted => {
                let sources =
                    terminal_check_tables::row(&elaboration.sources, machine, machine, at)?;
                unproved.push(UnprovedObligation {
                    machine,
                    source: ObligationSource::SynchronizationProgress(failure.operation),
                    kind: ObligationKind::OperationSafety {
                        site: terminal_psi::ExecutionSite::Operation(failure.operation),
                    },
                    site: source_of(sources, machine, at)?,
                    cause: UnprovedCause::NoDerivation,
                    detail: failure.cause.detail().into(),
                    statement: "cannot prove synchronization progress at this wait".into(),
                    consumed: None,
                });
            }
        }
    }
    if !unproved.is_empty() {
        // Classified after restated clauses are dropped: a published clause
        // fails as `ReturnDoesNotEstablish` even when its return's goal had
        // no rule, and must not turn an `Incomplete` program into `Reject`.
        let unproved = without_restated_clauses(unproved);
        return Ok(
            if unproved.iter().all(|entry| entry.cause.is_incomplete()) {
                RouteVerdict::Incomplete(unproved)
            } else {
                RouteVerdict::Rejected {
                    formations: Vec::new(),
                    violations: Vec::new(),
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
    for (machine, result) in discharged.machines.iter() {
        for (obligation, verdict) in result.verdicts.iter() {
            let Ok(crate::Discharged::TargetCondition(condition)) = verdict else {
                continue;
            };
            let owner = match condition.as_ref() {
                crate::TargetCondition::Predicate(condition) => {
                    let terminal_psi::ScalarConditionSubject::Declaration(owner) =
                        condition.subject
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
    }
    let mut array_extent_conditions = Vec::new();
    // The publications above edited the module, so the machine checks'
    // analyses no longer describe it. One bundle over the edited module
    // serves every machine here. Without one (a machine declared twice),
    // each machine asks alone, as before.
    let analyses = terminal_semantics::ModuleAnalyses::new(&elaboration.module)
        .map(|analyses| analyses.with_nominal_calls(&elaboration.nominal_calls))
        .ok();
    for machine in &elaboration.module.machines {
        let conditions = match &analyses {
            Some(analyses) => {
                terminal_semantics::array_extent_literal_conditions_in(analyses, machine)
            }
            None => {
                terminal_semantics::array_extent_literal_conditions(&elaboration.module, machine)
            }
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
            let terminal_psi::ScalarConditionSubject::Declaration(owner) = condition.subject else {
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
    // Only a published closure carries operation evidence seals. Generic check
    // forms and conformance witnesses are never published (`publication/publication.rs`
    // retains only their elaboration and discharge for advisories).
    let seals = if matches!(subject, JudgmentSubject::SelectedClosure(_))
        && elaboration.generic_binders.is_empty()
    {
        match discharged.operation_seals(&elaboration) {
            Ok(seals) => seals,
            Err(refused) => return fall_back_or_defect(Roster::of(&elaboration).locate(refused)),
        }
    } else {
        Vec::new()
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
    if elaboration.module.identities.invocation_scope().is_some() {
        let inferred = std::mem::take(&mut discharged.inferred_results);
        let results =
            crate::result_summaries::checked_results(inferred, &elaboration, &discharged)?;
        elaboration
            .module
            .identities
            .retain_checked_private_results(results)
            .map_err(|detail| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    MachineId::new(1).expect("one is nonzero"),
                    Construct::Machine,
                    detail,
                )
            })?;
        let inferred = std::mem::take(&mut discharged.inferred_calls);
        let receipts = inferred.checked(&elaboration, &discharged)?;
        elaboration
            .module
            .identities
            .retain_checked_private_inputs(receipts)
            .map_err(|detail| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    MachineId::new(1).expect("one is nonzero"),
                    Construct::Machine,
                    detail,
                )
            })?;
    }
    Ok(RouteVerdict::Accepted(Box::new(AcceptedClosure {
        elaboration,
        discharge: discharged,
        seals,
        optimization: None,
    })))
}
