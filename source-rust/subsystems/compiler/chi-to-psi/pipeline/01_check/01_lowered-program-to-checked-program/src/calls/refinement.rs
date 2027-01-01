// Proves callable contract refinement for abstract refinement witnesses and
// finalizes descriptor refinement evidence in the callable catalog.

#[cfg(any(test, feature = "test-support"))]
use terminal_check_tables::obligations::ObligationKind;
#[cfg(any(test, feature = "test-support"))]
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, RefusalReason};

/// Prove the required callable contract from the supplied published contract.
/// Formation, lifetime, progress and effect refinement remain separately owed
/// by the caller. An unsupported logical form keeps its precise refusal.
// The witness owns the required entry assumptions and calls an abstract
// supplied contract; we never inspect the supplied body here because doing so
// would strengthen its public contract with private implementation facts.
// Unlike whole-program `judge`, we leave abstract requirement rows intact and
// return only a proof verdict with no module publication.
#[cfg(any(test, feature = "test-support"))]
pub fn prove_callable_refinement(
    mut witness: Elaboration,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let discharged = crate::discharge(&mut witness, activity)?;
    let requirements = crate::effects::ceilings::MachineIdLookup::new(&witness.requirements);
    for (machine, result) in discharged.machines.iter() {
        if requirements.contains(machine) {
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
    finalize_descriptors(module, activity, &[])
}

// Only the exclusive contract checking scope can supply Pass 1 approvals.
// Imported evidence always enters through the public function above.
pub(crate) fn finalize_descriptors(
    module: &mut terminal_psi::TerminalModule,
    activity: &mut crate::ProofSearchActivity,
    retained: &[bool],
) -> Checked<()> {
    use terminal_semantics::calls::callable_refinement::{
        CallableRefinementGoalKind, callable_refinement_context, descriptor_refinement_goals,
        validate_callable_evidence_contracts_in,
    };
    validate_callable_interfaces(module)?;
    let descriptors = &module.execution.callables.descriptors;
    let Some(first) = descriptors.first() else {
        return Ok(());
    };
    let invalid = |detail: &str| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            first.machine,
            Construct::Machine,
            detail,
        )
    };
    // Obligation identities are global. Locate the first repeated occurrence
    // in catalog order before independent kernel checks consume their goals.
    let mut identities = descriptors
        .iter()
        .enumerate()
        .flat_map(|(slot, descriptor)| {
            descriptor
                .refinement_obligations
                .iter()
                .enumerate()
                .map(move |(position, &id)| (id, slot, position))
        })
        .collect::<Vec<_>>();
    identities.sort_unstable();
    let alias = identities
        .windows(2)
        .filter(|pair| pair[0].0 == pair[1].0)
        .map(|pair| (pair[1].1, pair[1].2))
        .min();
    let prepared = crate::formation::check_in_order(
        descriptors.len(),
        activity,
        |descriptor_index, activity| {
            let descriptor = &descriptors[descriptor_index];
            if retained.get(descriptor_index) == Some(&true) && alias.is_none() {
                return Ok((None, Ok(())));
            }
            let refuse = |reason, detail: &str| {
                crate::refusal(reason, descriptor.machine, Construct::Machine, detail)
            };
            let goals = descriptor_refinement_goals(module, descriptor.id)
                .map_err(|detail| refuse(RefusalReason::ForeignIdentity, detail))?;
            let context = callable_refinement_context(module, descriptor.contract)
                .map_err(|detail| refuse(RefusalReason::ForeignIdentity, detail))?;
            let derived = if descriptor.refinement_evidence.is_empty() {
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
                    .iter()
                    .map(|(id, goal)| {
                        crate::derive_contract_obligation(
                            descriptor.machine.into(),
                            &context,
                            *id,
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
                                )
                                .into_boxed_str();
                            }
                            refusal
                        })
                    })
                    .collect::<Checked<Vec<_>>>()?;
                Some(proof_evidence)
            } else {
                None
            };
            let evidence = derived.as_ref().unwrap_or(&descriptor.refinement_evidence);
            // Defer admission errors until every derivation and the shared
            // evidence lanes have succeeded, preserving serial error priority.
            let admission = (|| {
                if goals.len() != evidence.len() {
                    return Err(
                        "descriptor refinement has missing or extra proof evidence records",
                    );
                }
                for (position, ((id, goal), proof)) in goals.into_iter().zip(evidence).enumerate() {
                    if alias == Some((descriptor_index, position)) {
                        return Err("descriptor refinements alias an obligation identity");
                    }
                    proof_admission::verify_obligation(
                        &context,
                        &proof_admission::Obligation {
                            id,
                            proposition: goal.proposition,
                            class: proof_admission::ObligationClass::Derivable,
                        },
                        &[],
                        &[],
                        proof_admission::EvidenceRoute::ProofEvidenceDerived(proof.as_ref()),
                    ).map_err(|_| "descriptor contract refinement proof evidence does not establish its reconstructed goal")?;
                }
                Ok(())
            })();
            Ok((derived, admission))
        },
    )?;
    validate_callable_evidence_contracts_in(
        &module.execution.callables,
        &module.proofs.proposition_declarations,
        &module.proofs.proposition_applications,
        &module.proofs.evidence_terms,
        &module.proofs.evidence_contract_lanes,
    )
    .map_err(invalid)?;
    for (_, admission) in &prepared {
        admission.map_err(invalid)?;
    }
    for (slot, (derived, _)) in prepared.into_iter().enumerate() {
        if let Some(evidence) = derived {
            module.execution.callables.descriptors[slot].refinement_evidence = evidence;
        }
    }
    Ok(())
}

fn validate_callable_interfaces(module: &terminal_psi::TerminalModule) -> Checked<()> {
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
    Ok(())
}
