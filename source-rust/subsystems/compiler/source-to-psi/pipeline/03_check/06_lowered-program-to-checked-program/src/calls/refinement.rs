/*
A callable refinement is a proof under a published contract, not an executable
closure. The witness owns the required entry assumptions and calls an abstract
supplied contract. Ordinary discharge proves that call's requirements before
using its guarantees and proves every normal exit of the witness. The supplied
body is checked independently; reading it here would strengthen its public
contract with private implementation facts.

Whole-program `judge` deliberately refuses abstract requirement rows. This
operation instead returns only a proof verdict for the witness, with no module,
publication or executable acceptance. It leaves the abstract rows and their
Unsupported verdicts intact.
*/

#[cfg(any(test, feature = "test-support"))]
use terminal_check_tables::obligations::ObligationKind;
#[cfg(any(test, feature = "test-support"))]
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, RefusalReason};

/// Prove the required callable contract from the supplied published contract.
/// Formation, lifetime, progress and effect refinement remain separately owed
/// by the caller. An unsupported logical form keeps its precise refusal.
#[cfg(any(test, feature = "test-support"))]
pub fn prove_callable_refinement(
    mut witness: Elaboration,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let discharged = crate::discharge(&mut witness, activity)?;
    for (machine, result) in discharged.machines.iter() {
        if witness.requirements.contains(&machine) {
            continue;
        }
        // Every concrete body is owed, including all exits, loan judgments,
        // storage reads and consumption points of open invariant windows.
        // Abstract guarantees are premises only after their symbolic call;
        // they are never treated as proved implementation bodies here.
        let tables = terminal_check_tables::row(
            &witness.tables.machines,
            machine,
            machine,
            Construct::Machine,
        )?;
        for (obligation, verdict) in result.verdicts.iter() {
            let Err(refused) = verdict else { continue };
            let row = terminal_check_tables::row(
                &tables.obligations,
                obligation,
                machine,
                Construct::Obligation(obligation),
            )?;
            // A published clause restates its failing return. Report the
            // return's actual cause, especially NoRuleForGoalForm, instead
            // of converting an incomplete proof into ReturnDoesNotEstablish.
            // The return remains in this same obligation inventory and must
            // refuse below; no failing clause can disappear from the proof.
            if matches!(row.kind, ObligationKind::PublishedGuarantee { .. })
                && tables.obligations.iter().any(|(exit, row)| {
                    matches!(row.kind, ObligationKind::NormalGuarantee { published, .. } if published == obligation)
                        && matches!(result.verdicts.get(exit), Some(Err(refused)) if matches!(refused.reason, RefusalReason::Unproved(_)))
                })
            {
                continue;
            }
            return Err(refused.clone());
        }
        for used in &result.uses {
            used.verdict.as_ref().map_err(Clone::clone)?;
        }
        for consumed in &result.windows {
            consumed.verdict.as_ref().map_err(Clone::clone)?;
        }
    }
    // effects.md: "provider reach subset-of requirement reach ceiling, when
    // one is declared". The witness stands for the required contract and
    // calls the supplied one, so the per-call containment is that rule. A
    // supplied callable outside the ceiling is refused here, not reported
    // as a rejection: this operation has no rejection of its own. The same
    // containment on the entries axis is "Bound the entries of every
    // admitted implementation".
    if let Some(excess) = crate::ceilings::judge_declared_rows(&witness)?
        .into_iter()
        .next()
    {
        return Err(crate::refusal(
            RefusalReason::Conflict,
            excess.machine,
            excess.at,
            match excess.axis {
                crate::ceilings::Axis::Reach => {
                    "supplied callable accesses a service outside the allowed set"
                }
                crate::ceilings::Axis::Entries => {
                    "supplied callable enters a callback outside the required invokes ceiling"
                }
                crate::ceilings::Axis::Suspension => {
                    "supplied callable may suspend outside the required ceiling"
                }
                crate::ceilings::Axis::Blocking => {
                    "supplied callable may block outside the required ceiling"
                }
                crate::ceilings::Axis::Termination => {
                    "supplied callable lacks the required termination guarantee"
                }
            },
        ));
    }
    Ok(())
}

/// Complete the catalog's retained proof questions without any source-checker
/// hypotheses. Existing proof evidence records are replayed rather than replaced, so a
/// malformed imported proof never becomes a freshly trusted construction.
pub fn finalize_callable_refinements(
    module: &mut terminal_psi::TerminalModule,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    use terminal_semantics::calls::callable_refinement::{
        CallableRefinementGoalKind, callable_refinement_context, descriptor_refinement_goals,
        validate_callable_evidence_contracts_in, validate_descriptor_refinement_evidence,
    };
    // A real construction owes its operational contract before acceptance,
    // even if its logical refinement already has retained proof evidence records.
    // Abstract contract witnesses have no descriptor or nominal publication.
    if let Some(descriptor) = module.execution.callables.descriptors.first() {
        terminal_semantics::callable_envelopes::validate_callable_envelope_catalog(module)
            .map_err(|detail| {
                crate::refusal(
                    RefusalReason::ForeignIdentity,
                    descriptor.machine,
                    Construct::Machine,
                    detail,
                )
            })?;
        if let Err((descriptor_id, machine, detail)) =
            terminal_semantics::callable_envelopes::check_callable_descriptor_refinements(module)
        {
            let (site_machine, at) = module
                .machines
                .iter()
                .find_map(|candidate| {
                    candidate.operations().find_map(|operation| {
                        matches!(
                            operation.kind,
                            terminal_psi::OperationKind::SelectMachine { descriptor }
                                if descriptor == descriptor_id
                        )
                        .then_some((candidate.id, Construct::Operation(operation.id)))
                    })
                })
                .unwrap_or((machine, Construct::Machine));
            return Err(crate::refusal(
                RefusalReason::Conflict,
                site_machine,
                at,
                detail,
            ));
        }
    }
    terminal_semantics::calls::callable_refinement::validate_callable_result_refinements(module)
        .map_err(|error| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                error
                    .machine
                    .or_else(|| module.machines.first().map(|machine| machine.id))
                    .unwrap_or_else(|| {
                        semantic_vocabulary::MachineId::new(1).expect("first machine identity")
                    }),
                Construct::Machine,
                &error.detail,
            )
        })?;
    let mut prepared = Vec::with_capacity(module.execution.callables.descriptors.len());
    for descriptor in &module.execution.callables.descriptors {
        let refuse = |reason, detail: &str| {
            crate::refusal(reason, descriptor.machine, Construct::Machine, detail)
        };
        let goals = descriptor_refinement_goals(module, descriptor.id)
            .map_err(|detail| refuse(RefusalReason::ForeignIdentity, detail))?;
        if !descriptor.refinement_evidence.is_empty() {
            // Receiving admission below authenticates the exact retained
            // questions and proof evidence records, including their identity and count.
            continue;
        }
        let context = callable_refinement_context(module, descriptor.contract)
            .map_err(|detail| refuse(RefusalReason::ForeignIdentity, detail))?;
        let contract = module
            .execution
            .callables
            .contract(descriptor.contract)
            .ok_or_else(|| {
                refuse(
                    RefusalReason::ForeignIdentity,
                    "descriptor has no callable contract",
                )
            })?;
        let declarations = contract
            .scalar_parameters
            .iter()
            .chain(&contract.proof.erased_scalar_formals)
            .chain(contract.proof_result.scalar_ref())
            .map(|formal| (formal.id, formal.scalar_type))
            .collect::<Vec<_>>();
        let proof_evidence = goals
            .into_iter()
            .map(|(id, goal)| {
                crate::derive_contract_obligation(
                    descriptor.machine.into(),
                    &context,
                    id,
                    &goal.proposition,
                    &declarations,
                    activity,
                )
                .map_err(|mut refusal| {
                    if let CallableRefinementGoalKind::Crash { cause } = goal.kind
                        && matches!(refusal.reason, RefusalReason::Unproved(_))
                    {
                        refusal.detail = format!(
                            "cannot prove the runtime callable permits `{cause:?}` on this crash route: {}",
                            refusal.detail
                        );
                    }
                    refusal
                })
            })
            .collect::<Checked<Vec<_>>>()?;
        prepared.push((descriptor.id, proof_evidence));
    }
    if let Some(descriptor) = module.execution.callables.descriptors.first() {
        validate_callable_evidence_contracts_in(
            &module.execution.callables,
            &module.proofs.proposition_declarations,
            &module.proofs.proposition_applications,
            &module.proofs.evidence_terms,
            &module.proofs.evidence_contract_lanes,
        )
        .map_err(|detail| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                descriptor.machine,
                Construct::Machine,
                detail,
            )
        })?;
    }
    for (id, proof_evidence) in prepared {
        let descriptor = module
            .execution
            .callables
            .descriptors
            .iter_mut()
            .find(|row| row.id == id)
            .expect("prepared descriptors remain in the borrowed catalog");
        descriptor.refinement_evidence = proof_evidence;
    }
    if let Some(descriptor) = module.execution.callables.descriptors.first() {
        validate_descriptor_refinement_evidence(module).map_err(|detail| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                descriptor.machine,
                Construct::Machine,
                detail,
            )
        })?;
    }
    Ok(())
}
