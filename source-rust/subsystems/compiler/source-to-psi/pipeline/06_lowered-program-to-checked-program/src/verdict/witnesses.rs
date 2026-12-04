//! Generic form examination, concrete witness scheduling, and carried discharge reuse.

use semantic_vocabulary::MachineId;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};

use super::diagnostics::Roster;
use super::examination::{Examined, examine};
use super::{AppliedContracts, RouteVerdict, judge_owing_with_activity};
use crate::refusal;

pub(super) type WitnessExamination = Result<Examined, Checked<RouteVerdict>>;

/// One examined witness, with the refusals its examination put beside its verdict.
pub(super) type ExaminedWitness = (WitnessExamination, Vec<Refusal>);

/// Examines `witnesses` on workers when there are several. The result is in
/// the order given.
pub(super) fn examine_witnesses(
    witnesses: Vec<Checked<Elaboration>>,
    forms: &[GenericForm],
    laws: &[crate::laws::LawJudgment],
    activity: &mut crate::ProofSearchActivity,
) -> Vec<ExaminedWitness> {
    schedule_witnesses(witnesses, activity, |witness, local| {
        let mut further = Vec::new();
        let witness_carried = witness
            .as_ref()
            .map(|elaboration| carried_for_witness(elaboration, forms))
            .unwrap_or_default();
        let examined = examine(witness, &witness_carried, laws, None, local, &mut further);
        (examined, further)
    })
}

fn schedule_witnesses<T: Send>(
    witnesses: Vec<Checked<Elaboration>>,
    activity: &mut crate::ProofSearchActivity,
    examine: impl Fn(Checked<Elaboration>, &mut crate::ProofSearchActivity) -> T + Sync,
) -> Vec<T> {
    let examine_one = |witness, parent: &crate::ProofSearchActivity| {
        let mut local = parent.independent_scope();
        let result = examine(witness, &mut local);
        (result, local)
    };
    if worker_budget::current_workers() == 1 || witnesses.len() < 2 {
        return witnesses
            .into_iter()
            .map(|witness| {
                let (result, local) = examine_one(witness, activity);
                activity.merge(local);
                result
            })
            .collect();
    }
    use rayon::prelude::*;
    // Independently lowered witnesses range from a two-block adapter to a
    // whole filesystem traversal. Start the largest closures first, then
    // restore their source order for diagnostics and proof accounting.
    let mut scheduled: Vec<_> = witnesses.into_iter().enumerate().collect();
    scheduled.sort_by_cached_key(|(_, witness)| {
        std::cmp::Reverse(witness.as_ref().map_or(0, |e| {
            e.module
                .machines
                .iter()
                .map(|machine| machine.blocks.len())
                .sum::<usize>()
        }))
    });
    let mut results: Vec<_> = scheduled
        .into_par_iter()
        .with_max_len(1)
        .map(|(index, witness)| (index, examine_one(witness, activity)))
        .collect();
    results.sort_unstable_by_key(|(index, _)| *index);
    results
        .into_iter()
        .map(|(_, (examined, local_activity))| {
            activity.merge(local_activity);
            examined
        })
        .collect()
}

/// Each specialized machine inside a modular witness matched to the checked
/// generic forms of its template declaration identity. `Carry::new` still
/// checks exact body correspondence and parameter instantiation before any
/// certificate or identity proof is reused.
fn carried_for_witness<'a>(
    witness: &Elaboration,
    forms: &'a [GenericForm],
) -> Vec<crate::Carried<'a>> {
    let Some(entry) = MachineId::new(1) else {
        return Vec::new();
    };
    let mut carried = Vec::new();
    for machine in &witness.module.machines {
        let Some(specialization) = machine
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.specialization.as_ref())
        else {
            continue;
        };
        let mut candidates = Vec::new();
        for form in forms {
            let GenericForm::Examined { examined, .. } = form else {
                continue;
            };
            let generic = &examined.elaboration;
            let matches_template = generic
                .module
                .machine(entry)
                .and_then(|declared| declared.declaration.as_ref())
                .map(|declared| &declared.machine)
                .or_else(|| {
                    generic
                        .generic_callable_declarations
                        .iter()
                        .find(|declared| declared.machine == entry)
                        .map(|declared| &declared.declaration.machine)
                })
                .is_some_and(|declared| {
                    specialization.template.same_identity_as(
                        &witness.module.identities,
                        declared,
                        &generic.module.identities,
                    )
                });
            if matches_template {
                candidates.push(crate::CarriedForm {
                    generic,
                    found: &examined.discharged,
                    selections: Vec::new(),
                });
            }
        }
        if !candidates.is_empty() {
            carried.push(crate::Carried {
                specialization: machine.id,
                forms: candidates,
            });
        }
    }
    carried
}

/// The machines one judgment refuses as not supported yet, one refusal for
/// each: the first that machine meets, in machine order. The first becomes
/// the verdict and the rest are reported beside it.
#[derive(Default)]
pub(super) struct Unsupported(Vec<(MachineId, Refusal)>);

impl Unsupported {
    pub(super) fn note(&mut self, machine: MachineId, refused: Refusal) {
        if self.0.iter().all(|(noted, _)| *noted != machine) {
            self.0.push((machine, refused));
        }
    }

    /// The first refusal, with the rest put in `further`, each named and
    /// placed by `roster`.
    pub(super) fn verdict(self, roster: Roster<'_>, further: &mut Vec<Refusal>) -> Option<Refusal> {
        let mut refused = self.0.into_iter().map(|(machine, mut refused)| {
            if matches!(refused.site, terminal_check_tables::RefusalSite::Program) {
                refused.site =
                    terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine);
            }
            roster.locate(refused)
        });
        let first = refused.next()?;
        further.extend(refused);
        Some(first)
    }
}

/// One check form of a generic machine, in the order its verdict is listed.
pub(super) enum GenericForm {
    /// Discharged, its verdict not yet drawn. `template` is the generic
    /// machine it is the form of.
    Examined {
        template: symbols::SymbolHandle,
        examined: Examined,
    },
    /// Its verdict, reached before a discharge: preparation or checking refused.
    Decided(Checked<RouteVerdict>),
}

/// The selection of the closure at `selection`, with its conformance
/// witness and the witness's discharge: the proof that the selected
/// implementation refines the requirement (`crate::lowering::
/// elaborate_witness`).
pub(super) struct Witnessed<'a> {
    selection: usize,
    examined: &'a Examined,
}

/// The conformance witness of each selection a machine of `closure` makes
/// when that machine was generated from a generic machine with a discharged
/// form. A selection whose witness the route does not lower has none, and
/// the obligations that would cite it are decided as in any closed machine.
pub(super) fn witnesses<'a>(
    closure: &Elaboration,
    forms: &[GenericForm],
    specializations: &arena::IdTable<MachineId, Option<symbols::SymbolHandle>>,
    selections: &[(usize, usize)],
    examined: &'a [WitnessExamination],
) -> Vec<Witnessed<'a>> {
    let mut witnessed = Vec::with_capacity(selections.len());
    for &(selection, witness) in selections {
        let Some(selected) = closure.selections.get(selection) else {
            continue;
        };
        if !specializations
            .get(selected.caller)
            .copied()
            .flatten()
            .is_some_and(|template| has_form(forms, template))
        {
            continue;
        }
        let Some(Ok(examined)) = examined.get(witness) else {
            continue;
        };
        witnessed.push(Witnessed {
            selection,
            examined,
        });
    }
    witnessed
}

fn has_form(forms: &[GenericForm], template: symbols::SymbolHandle) -> bool {
    forms.iter().any(|form| {
        matches!(form, GenericForm::Examined { template: declared, .. } if *declared == template)
    })
}

/// Each machine of `closure` stage 04 generated from a generic machine with
/// a discharged form, with the forms it may take its certificates from and,
/// for each form, the selection made for each machine parameter that form
/// names.
pub(super) fn carried<'a>(
    closure: &Elaboration,
    forms: &'a [GenericForm],
    witnesses: &'a [Witnessed<'a>],
    specializations: &arena::IdTable<MachineId, Option<symbols::SymbolHandle>>,
) -> Vec<crate::Carried<'a>> {
    // Prepare the actual record-binding family once for each immutable check form.
    // Borrow profiles; only the instance membership roster owns copied IDs.
    let forms: Vec<_> = forms
        .iter()
        .filter_map(|form| {
            let GenericForm::Examined { template, examined } = form else {
                return None;
            };
            let mut bindings: Vec<_> = examined
                .elaboration
                .static_schemas
                .iter()
                .flat_map(|schema| &schema.bindings)
                .collect();
            bindings.sort_unstable_by_key(|binding| {
                (
                    binding.parameter.arena_index(),
                    binding.parameter.generation(),
                )
            });
            let mut record_instances: Vec<_> = bindings
                .iter()
                .flat_map(|binding| &binding.members)
                .flat_map(|member| &member.instances)
                .map(|instance| instance.machine)
                .collect();
            record_instances.sort_unstable();
            record_instances.dedup();
            Some((template, examined, bindings, record_instances))
        })
        .collect();
    let mut carried = Vec::new();
    for (specialization, _) in closure.machines.iter() {
        let Some(Some(template)) = specializations.get(specialization) else {
            continue;
        };
        let mut candidates = Vec::new();
        for (declared, examined, bindings, record_instances) in &forms {
            if *declared != template {
                continue;
            }
            let generic = &examined.elaboration;
            let mut selections = Vec::new();
            for witnessed in witnesses {
                let Some(selected) = closure.selections.get(witnessed.selection) else {
                    continue;
                };
                if selected.caller != specialization {
                    continue;
                }
                let record = selected
                    .source_operand
                    .as_ref()
                    .and_then(|operand| operand.static_record.as_ref());
                let requirement = if let Some(record) = record {
                    let parameter = (
                        record.parameter.arena_index(),
                        record.parameter.generation(),
                    );
                    let start = bindings.partition_point(|binding| {
                        (
                            binding.parameter.arena_index(),
                            binding.parameter.generation(),
                        ) < parameter
                    });
                    let end = bindings.partition_point(|binding| {
                        (
                            binding.parameter.arena_index(),
                            binding.parameter.generation(),
                        ) <= parameter
                    });
                    let mut instances = bindings[start..end].iter().filter_map(|binding| {
                        binding.instance(
                            record.parameter,
                            &record.application,
                            selected.declaring_trait,
                            selected.requirement,
                            &selected.value_arguments,
                        )
                    });
                    match (instances.next(), instances.next()) {
                        (Some(instance), None) => Some(instance),
                        _ => None,
                    }
                } else {
                    generic
                        .machines
                        .iter()
                        .find(|(machine, symbol)| {
                            **symbol == selected.requirement
                                && generic.requirements.contains(machine)
                                && generic.value_arguments.get(*machine)
                                    == Some(&selected.value_arguments)
                                && record_instances.binary_search(machine).is_err()
                        })
                        .map(|(machine, _)| machine)
                };
                if let Some(requirement) = requirement {
                    selections.push(crate::Selection {
                        requirement,
                        witness: &witnessed.examined.elaboration,
                        refinement: &witnessed.examined.discharged,
                    });
                }
            }
            candidates.push(crate::CarriedForm {
                generic,
                found: &examined.discharged,
                selections,
            });
        }
        if !candidates.is_empty() {
            carried.push(crate::Carried {
                specialization,
                forms: candidates,
            });
        }
    }
    carried
}

/// The check forms of `templates`, the subject's generic machines, and of
/// every generic machine those forms apply, in the order they are met, each
/// discharged and awaiting its verdict.
///
/// Applied generic helpers retain their actual bodies in the same form.
/// Ordinary component lowering checks every call, tail transfer and ranking
/// edge, and the ordinary verdict checks those bodies. Independent forms still
/// check each declaration universally. Only actual abstract requirements leave
/// their body obligations to exact implementation witnesses.
pub(super) fn examine_generic_forms(
    forms: Vec<terminal_check_tables::compilation::GenericForms>,
    laws: &[crate::laws::LawJudgment],
    identities: &[terminal_check_tables::mathematics::IdentityTable],
    activity: &mut crate::ProofSearchActivity,
    further: &mut Vec<Refusal>,
) -> Vec<GenericForm> {
    let count = forms.len();
    let examine_one = |declaration: usize,
                       form: terminal_check_tables::compilation::GenericForms,
                       activity: &mut crate::ProofSearchActivity,
                       further: &mut Vec<Refusal>| {
        let mut examined = Vec::new();
        let template = form.template;
        if form
            .applies
            .as_ref()
            .is_none_or(|applied| applied.iter().any(|position| *position >= count))
        {
            let first = MachineId::new(1).expect("1 is nonzero");
            examined.push(GenericForm::Decided(Err(refusal(
                RefusalReason::ForeignIdentity,
                first,
                Construct::Machine,
                &format!(
                    "generic machine `{}` has an incomplete dependency roster",
                    form.name
                ),
            ))));
            return examined;
        }
        match form.forms {
            Ok(forms) => examined.extend(forms.into_iter().enumerate().map(|(position, form)| {
                // The Identity table stage 05 wrote for this form.
                let table = identities.iter().find(|table| {
                    u32::try_from(declaration).is_ok_and(|declaration| {
                        u32::try_from(position)
                            .is_ok_and(|position| table.form == (declaration, position))
                    })
                });
                match examine(Ok(form), &[], laws, table, activity, further) {
                    Ok(examined) => GenericForm::Examined { template, examined },
                    Err(decided) => GenericForm::Decided(decided),
                }
            })),
            Err(refused) => examined.push(GenericForm::Decided(judge_owing_with_activity(
                Err(refused),
                AppliedContracts::Undecided,
                activity,
            ))),
        }
        examined
    };
    if count < 2 || worker_budget::current_workers() == 1 {
        return forms
            .into_iter()
            .enumerate()
            .flat_map(|(declaration, form)| examine_one(declaration, form, activity, further))
            .collect();
    }
    // Keep the original inputs for later declarations until earlier searches
    // have charged their allowance. Only a stale speculative verdict is rerun.
    use rayon::prelude::*;
    let mut examined = Vec::new();
    let mut forms = forms.into_iter().enumerate();
    while forms.len() != 0 {
        let batch: Vec<_> = forms
            .by_ref()
            .take(worker_budget::current_workers())
            .collect();
        let results: Vec<_> = batch
            .into_par_iter()
            .enumerate()
            .map(|(position, (declaration, form))| {
                let retry = (position != 0).then(|| form.clone());
                let mut search = activity.continuation();
                let mut refusals = Vec::new();
                let result = examine_one(declaration, form, &mut search, &mut refusals);
                (declaration, retry, result, search, refusals)
            })
            .collect();
        let mut stale = false;
        for (declaration, retry, result, mut search, refusals) in results {
            activity.record_continuation_work(&mut search);
            if stale {
                examined.extend(examine_one(
                    declaration,
                    retry.expect("later declaration in batch"),
                    activity,
                    further,
                ));
            } else {
                stale = activity.finish_continuation(search);
                further.extend(refusals);
                examined.extend(result);
            }
        }
    }
    examined
}

#[cfg(test)]
mod scheduling_tests {
    use super::*;

    #[test]
    fn independent_witnesses_keep_the_product_policy_and_report_all_work() {
        let context = semantic_vocabulary::PropositionContext::default();
        let tables = terminal_check_tables::MachineTables::default();
        for workers in [1, 3] {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let mut activity = crate::ProofSearchActivity::default();
                    activity.set_index_expansion_terms(7);
                    let start_search = |activity: &mut crate::ProofSearchActivity| {
                        let _ =
                            crate::prove::Prover::new(&context, &[], &[], &tables.values, activity);
                    };
                    start_search(&mut activity);
                    let witness = Err(refusal(
                        RefusalReason::Unsupported,
                        MachineId::new(1).unwrap(),
                        Construct::Machine,
                        "test witness",
                    ));
                    let results = schedule_witnesses(
                        vec![witness.clone(), witness],
                        &mut activity,
                        |_, local| {
                            let start = (local.started(), local.index_expansion_terms());
                            start_search(local);
                            start
                        },
                    );
                    assert_eq!(results, [(0, 7); 2]);
                    assert_eq!(activity.started(), 3);
                });
        }
    }
}

#[cfg(test)]
mod unsupported_tests {
    use super::super::diagnostics::Roster;
    use super::*;

    fn refused(machine: u64, detail: &str) -> Refusal {
        refusal(
            RefusalReason::Unsupported,
            MachineId::new(machine).unwrap(),
            Construct::Machine,
            detail,
        )
    }

    /// One refusal per machine, the first that machine meets, in the order
    /// the machines were judged; the first is the verdict, the rest go on.
    #[test]
    fn each_machine_is_refused_once_and_the_first_is_the_verdict() {
        let mut unsupported = Unsupported::default();
        for (machine, detail) in [(2, "a"), (2, "b"), (5, "c"), (3, "d"), (5, "e")] {
            unsupported.note(MachineId::new(machine).unwrap(), refused(machine, detail));
        }
        let mut further = Vec::new();
        let (names, sources) = (arena::IdTable::default(), arena::IdTable::default());
        let roster = Roster {
            names: &names,
            sources: &sources,
        };
        let first = unsupported.verdict(roster, &mut further).unwrap();
        assert_eq!(first.detail, "a");
        let rest: Vec<_> = further
            .iter()
            .map(|refused| refused.detail.as_str())
            .collect();
        assert_eq!(rest, ["c", "d"]);
        assert!(
            Unsupported::default()
                .verdict(roster, &mut further)
                .is_none()
        );
    }
}
