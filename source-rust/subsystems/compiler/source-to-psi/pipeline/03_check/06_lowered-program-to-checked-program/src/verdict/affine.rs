// Runs whole-module affine ownership and reference-end verification across worker threads while preserving machine-order refusal semantics.

use semantic_vocabulary::MachineId;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_semantics::reference_ends::ErrorKind;

use super::RouteVerdict;
use super::diagnostics::{Roster, UnestablishedUse, fall_back_or_defect, source_of};
use super::witnesses::Unsupported;
use crate::refusal;

/// The verdict on a closure whose module has no shared analyses because it
/// declares one machine twice. Duplicate machine identities violate the lowered
/// module invariant and refuse as `ForeignIdentity`.
pub(super) fn no_shared_analyses(
    elaboration: &Elaboration,
    error: terminal_semantics::descriptor_results::DescriptorGraphError,
) -> Checked<RouteVerdict> {
    let module = &elaboration.module;
    fall_back_or_defect(
        Roster::of(elaboration).locate(refusal(
            RefusalReason::ForeignIdentity,
            error.machine(),
            error
                .operation(module)
                .map(Construct::Operation)
                .unwrap_or(Construct::Machine),
            &error.in_module(module),
        )),
    )
}

/// Classifies a reference-disposition error from `reference_ends::candidates_in`:
/// bounded slot-inventory and cyclic-ancestry limits remain `Unsupported`, while
/// missing declarations, non-dense machine tables, and broken paths are IR defects.
pub(crate) enum AffineStreamFailure {
    NoSharedAnalyses(terminal_semantics::descriptor_results::DescriptorGraphError),
    ReferenceEndError(terminal_semantics::reference_ends::Error),
    Refused(Refusal),
    Decided(Checked<RouteVerdict>),
    Unsupported(Vec<(MachineId, Refusal)>),
}

/// Locate a reference-end analysis error against the elaboration's source map.
pub(super) fn locate_reference_end_error(
    elaboration: &Elaboration,
    error: terminal_semantics::reference_ends::Error,
) -> Checked<RouteVerdict> {
    let concerns = error
        .edge
        .map(Construct::Edge)
        .or_else(|| error.operation.map(Construct::Operation))
        .or_else(|| error.block.map(Construct::Block))
        .unwrap_or(Construct::Machine);
    let mut located = Roster::of(elaboration).locate(refusal(
        reference_end_refusal_reason(error.kind),
        error.machine,
        concerns,
        &error.detail,
    ));
    // When a terminator edge has no authored span, prefer the cyclic
    // loan-formation operation span before falling back to the machine.
    if error.edge.is_some()
        && let Some(operation) = error.operation
        && let Some(sources) = elaboration.sources.get(error.machine)
        && sources
            .edges
            .get(error.edge.expect("checked above"))
            .and_then(|origin| origin.authored_span())
            .is_none()
        && let Some(span) = sources
            .operations
            .get(operation)
            .and_then(|origin| origin.authored_span())
    {
        located.source_span = Some(span);
    }
    fall_back_or_defect(located)
}

pub(crate) fn reference_end_refusal_reason(kind: ErrorKind) -> RefusalReason {
    if kind.is_analysis_limit() {
        RefusalReason::Unsupported
    } else {
        RefusalReason::ForeignIdentity
    }
}

pub(super) fn check_affine(
    elaboration: &Elaboration,
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    pass_one_reuse: Option<&crate::PassOneMachineReuse>,
    prelude_plan: Option<&crate::publication::prelude_reuse::PreludeClosurePlan>,
    further: &mut Vec<Refusal>,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Result<(Vec<UnestablishedUse>, crate::VerifiedAffine), Checked<RouteVerdict>> {
    let _phase = monitor.phase("check_affine");
    let mut affine_unestablished = Vec::new();
    let mut verified_borrow_ends = Vec::new();
    let mut claims = Vec::with_capacity(elaboration.module.machines.len());
    // A machine the affine check cannot judge yet is one refusal; the check
    // goes on with the next machine, and the first such refusal becomes the
    // verdict with the rest beside it.
    let mut unsupported = Unsupported::default();
    // Only accepted plans whose body and transitive storage dependencies
    // survived optimization can occupy an affine reuse slot.
    let reference_ends =
        compute_reference_ends(elaboration, analyses, pass_one_reuse, prelude_plan, monitor)?;
    // Plans are computed on the workers, then read in machine order: the
    // first deciding refusal and the noted machines are those one pass meets.
    let plans = plan_affine_machines(
        analyses,
        &reference_ends,
        pass_one_reuse,
        prelude_plan,
        monitor,
    );
    for (machine, planned) in plans {
        let (unavailable, borrowed_header_ends) = match planned {
            Some(Ok(verified)) => {
                claims.push((machine, verified.claims));
                (verified.unavailable, verified.borrowed_header_ends)
            }
            Some(Err(AffineRefusal::Unsupported(refused))) => {
                unsupported.note(machine, refused);
                continue;
            }
            Some(Err(AffineRefusal::Refused(refused))) => {
                return Err(fall_back_or_defect(Roster::of(elaboration).locate(refused)));
            }
            Some(Err(AffineRefusal::Decided(verdict))) => return Err(verdict),
            // A machine is skipped only after an earlier one decided the
            // verdict, so reading reaches no skipped machine.
            None => {
                return Err(Err(refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    Construct::Machine,
                    "the affine check skipped a machine without an earlier refusal",
                )));
            }
        };
        let sources = elaboration.sources.get(machine).ok_or_else(|| {
            Err(refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                "affine machine has no source correspondence",
            ))
        })?;
        if unavailable.is_empty() && !borrowed_header_ends.is_empty() {
            verified_borrow_ends.push((machine, borrowed_header_ends));
        }
        for unavailable in unavailable {
            let at = match unavailable.site {
                terminal_semantics::plain_affine::Site::Operation(operation) => {
                    Construct::Operation(operation)
                }
                terminal_semantics::plain_affine::Site::Edge(edge) => Construct::Edge(edge),
            };
            let detail = if unavailable.reason
                == terminal_semantics::plain_affine::UnavailableReason::Use
                && let Some(body) = analyses.machine(machine)
                && let Some(names) = elaboration.names.get(machine)
                && let Some(name) =
                    super::diagnostics::owned_local_name(body, sources, names, unavailable.place)
            {
                format!("cannot use `{name}`: {}", unavailable.message())
            } else {
                unavailable.message().to_owned()
            };
            affine_unestablished.push(UnestablishedUse {
                machine,
                at,
                site: Some(source_of(sources, machine, at).map_err(Err)?),
                detail: std::sync::Arc::from(detail),
                declared: None,
            });
        }
    }
    if let Some(first) = unsupported.verdict(Roster::of(elaboration), further) {
        return Err(Ok(RouteVerdict::FallBack(first)));
    }
    // The established ownership frontier belongs to this elaboration.
    // Replay adds logical call requirements and guarantees without changing
    // the structural operations, selected edges, or their cleanup schedules.
    if verified_borrow_ends.len() > 1
        && !verified_borrow_ends.is_sorted_by_key(|(machine, _)| *machine)
    {
        verified_borrow_ends.sort_unstable_by_key(|(machine, _)| *machine);
    }
    if claims.len() > 1 && !claims.is_sorted_by_key(|(machine, _)| *machine) {
        claims.sort_unstable_by_key(|(machine, _)| *machine);
    }
    Ok((
        affine_unestablished,
        crate::VerifiedAffine {
            borrow_ends: std::sync::Arc::from(verified_borrow_ends),
            claims,
        },
    ))
}

/// Compute reference-end candidates once for the subset of machines that are
/// not satisfied by prelude reuse or Pass 1 machine reuse.
pub(crate) fn compute_reference_ends(
    elaboration: &Elaboration,
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    pass_one_reuse: Option<&crate::PassOneMachineReuse>,
    prelude_plan: Option<&crate::publication::prelude_reuse::PreludeClosurePlan>,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Result<
    arena::IdTable<MachineId, terminal_semantics::reference_ends::Candidates>,
    Checked<RouteVerdict>,
> {
    let has_prelude_hits = prelude_plan.is_some_and(|plan| plan.has_any_hits());
    let unverified_machines: Option<Vec<MachineId>> =
        if has_prelude_hits || pass_one_reuse.is_some() {
            Some(
                elaboration
                    .module
                    .machines
                    .iter()
                    .enumerate()
                    .filter(|(slot, _)| {
                        if prelude_plan
                            .and_then(|plan| plan.hit_for_slot(*slot))
                            .is_some()
                        {
                            return false;
                        }
                        if let Some(reuse) = pass_one_reuse
                            && reuse.can_reuse_machine(*slot)
                        {
                            return false;
                        }
                        true
                    })
                    .map(|(_, machine)| machine.id)
                    .collect(),
            )
        } else {
            None
        };
    let _sub = monitor.phase("check_affine/reference_ends");
    terminal_semantics::reference_ends::candidates_for_machines_in(
        analyses,
        unverified_machines.as_deref(),
    )
    .map_err(|error| locate_reference_end_error(elaboration, error))
}

/// Convert a machine's affine unavailable-use findings into located diagnostics.
pub(crate) fn locate_unavailable(
    sources: &arena::IdTable<MachineId, terminal_check_tables::program::MachineSources>,
    names: &terminal_check_tables::CheckingRows<
        MachineId,
        terminal_check_tables::names::MachineNames,
    >,
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: MachineId,
    unavailable: Vec<terminal_semantics::plain_affine::Unavailable>,
) -> Checked<Vec<UnestablishedUse>> {
    let machine_sources = sources.get(machine).ok_or_else(|| {
        refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Machine,
            "affine machine has no source correspondence",
        )
    })?;
    let mut located = Vec::with_capacity(unavailable.len());
    for missing in unavailable {
        let at = match missing.site {
            terminal_semantics::plain_affine::Site::Operation(operation) => {
                Construct::Operation(operation)
            }
            terminal_semantics::plain_affine::Site::Edge(edge) => Construct::Edge(edge),
        };
        let detail = if missing.reason == terminal_semantics::plain_affine::UnavailableReason::Use
            && let Some(body) = analyses.machine(machine)
            && let Some(machine_names) = names.get(machine)
            && let Some(name) = super::diagnostics::owned_local_name(
                body,
                machine_sources,
                machine_names,
                missing.place,
            ) {
            format!("cannot use `{name}`: {}", missing.message())
        } else {
            missing.message().to_owned()
        };
        located.push(UnestablishedUse {
            machine,
            at,
            site: Some(source_of(machine_sources, machine, at)?),
            detail: std::sync::Arc::from(detail),
            declared: None,
        });
    }
    Ok(located)
}

/// Why one machine has no affine plan.
pub(crate) enum AffineRefusal {
    /// The check cannot judge this machine yet. Later machines are still
    /// checked, and the first such machine becomes the verdict.
    Unsupported(Refusal),
    /// The machine is refused at a construct the closure's roster locates.
    Refused(Refusal),
    /// The verdict as the check reports it, without locating it.
    Decided(Checked<RouteVerdict>),
}

impl AffineRefusal {
    fn of(refused: Refusal) -> Self {
        if refused.reason == RefusalReason::Unsupported {
            Self::Unsupported(refused)
        } else {
            Self::Refused(refused)
        }
    }

    /// Whether this refusal decides the verdict, so that no later machine's
    /// plan can be read.
    pub(crate) fn decides(&self) -> bool {
        !matches!(self, Self::Unsupported(_))
    }
}

/// Compact per-machine affine verification output streamed directly into
/// per-machine proof discharge and dropped immediately once that machine finishes.
pub(crate) struct VerifiedMachineAffine {
    pub(crate) unavailable: Vec<terminal_semantics::plain_affine::Unavailable>,
    pub(crate) borrowed_header_ends:
        std::sync::Arc<[(semantic_vocabulary::EdgeId, semantic_vocabulary::PlaceId)]>,
    pub(crate) claims: crate::minted::ReceivedClaims,
}

/// The affine plan of every machine of the bundle's module, in machine
/// order. Each plan reads only the shared analyses and that machine's
/// reference-end candidates, so the machines are planned on the invocation's
/// workers. A machine after one whose refusal decides the verdict may be
/// skipped (`None`); reading in machine order returns at that refusal before
/// it reaches a skipped machine.
fn plan_affine_machines(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    reference_ends: &arena::IdTable<MachineId, terminal_semantics::reference_ends::Candidates>,
    pass_one_reuse: Option<&crate::PassOneMachineReuse>,
    prelude_plan: Option<&crate::publication::prelude_reuse::PreludeClosurePlan>,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Vec<(
    MachineId,
    Option<Result<VerifiedMachineAffine, AffineRefusal>>,
)> {
    let plan = |machine: MachineId| {
        let _guard = monitor.machine("check_affine", machine, 0, 0);
        if let Some(plan) = prelude_plan
            && let Ok(slot) = usize::try_from(machine.get() - 1)
            && let Some(entry) = plan.hit_for_slot(slot)
        {
            return Ok(VerifiedMachineAffine {
                unavailable: Vec::new(),
                borrowed_header_ends: std::sync::Arc::from(entry.borrowed_header_ends),
                claims: entry.claims.clone(),
            });
        }
        let _ = pass_one_reuse;
        let candidates = reference_ends.get(machine);
        affine_plan(analyses, machine, candidates, None)
    };
    let machines = &analyses.module().machines;
    if worker_budget::current_workers() == 1 || machines.len() < 2 {
        let mut plans = Vec::with_capacity(machines.len());
        for machine in machines {
            let planned = plan(machine.id);
            let decided = planned.as_ref().is_err_and(AffineRefusal::decides);
            plans.push((machine.id, Some(planned)));
            if decided {
                break;
            }
        }
        return plans;
    }
    use std::sync::atomic::{AtomicUsize, Ordering};
    use worker_budget::prelude::*;
    // Record the earliest machine index with a deciding refusal so later
    // worker jobs can bail out early; reading results in machine order still
    // stops at that earliest refusal before reaching any skipped (`None`) slot.
    let first_decided = AtomicUsize::new(usize::MAX);
    machines
        .par_iter()
        .enumerate()
        .with_max_len(1)
        .map(|(position, machine)| {
            if position > first_decided.load(Ordering::Relaxed) {
                return (machine.id, None);
            }
            let planned = plan(machine.id);
            if planned.as_ref().is_err_and(AffineRefusal::decides) {
                first_decided.fetch_min(position, Ordering::Relaxed);
            }
            (machine.id, Some(planned))
        })
        .collect()
}

/// The affine plan of `machine`: its dead stored references each have an
/// explicit last-use disposition, and its owned values are used affinely.
/// Beside it, what the claim receiver (`minted::follow_the_lowered_form`)
/// reads from the same verification walk. Only a candidate can produce a
/// missing last-use disposition, so an empty candidate set needs no plan.
pub(crate) fn affine_plan(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: MachineId,
    candidates: Option<&terminal_semantics::reference_ends::Candidates>,
    history: Option<&terminal_semantics::reference_ends::ReferenceHistory<'_>>,
) -> Result<VerifiedMachineAffine, AffineRefusal> {
    let candidates = candidates.ok_or_else(|| {
        AffineRefusal::Decided(Err(refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Machine,
            "reference disposition lost its machine",
        )))
    })?;
    let walks = analyses
        .affine(machine)
        .map_err(|error| AffineRefusal::of(crate::minted::affine_refusal(machine, error)))?
        .with_reference_history(history);
    if !candidates.is_empty() {
        let ends = walks
            .plan_reference_ends(candidates)
            .map_err(|error| AffineRefusal::of(crate::minted::affine_refusal(machine, error)))?;
        if !ends.reference_ends.is_empty() {
            return Err(AffineRefusal::Decided(fall_back_or_defect(refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                "a dead stored reference has no explicit last-use disposition",
            ))));
        }
    }
    let (plan, received) = walks
        .verify_with_claims()
        .map_err(|error| AffineRefusal::of(crate::minted::affine_refusal(machine, error)))?;
    let claims = received
        .map(std::sync::Arc::new)
        .map_err(|error| crate::minted::affine_refusal(machine, error));
    Ok(VerifiedMachineAffine {
        unavailable: plan.unavailable,
        borrowed_header_ends: std::sync::Arc::from(plan.borrowed_header_ends),
        claims,
    })
}

#[cfg(test)]
mod refusal_tests {
    use super::*;

    fn minimal_elaboration() -> Elaboration {
        crate::test_pipeline::lower_entry_with_core("machine entry() {}")
    }

    #[test]
    fn duplicate_machine_analyses_and_reference_end_reasons_separate_ir_defects() {
        let machine_1 = MachineId::new(1).unwrap();
        let elaboration = minimal_elaboration();
        let defect = no_shared_analyses(
            &elaboration,
            terminal_semantics::descriptor_results::DescriptorGraphError::MissingOrAmbiguousMachine(
                machine_1,
            ),
        )
        .expect_err("duplicate machine IDs must refuse as an IR defect");
        assert_eq!(defect.reason, RefusalReason::ForeignIdentity);

        for kind in [
            ErrorKind::CyclicAncestry,
            ErrorKind::NonFiniteInventory,
            ErrorKind::InexactReferenceBacking,
        ] {
            assert_eq!(
                reference_end_refusal_reason(kind),
                RefusalReason::Unsupported
            );
        }
        assert_eq!(
            reference_end_refusal_reason(ErrorKind::InvalidIdentity),
            RefusalReason::ForeignIdentity
        );
    }
}
