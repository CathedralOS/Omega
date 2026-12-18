// Schedules generic form and conformance witness examinations across workers and maps checked proofs for reuse (`Carried`) in specialized closures.

use semantic_vocabulary::MachineId;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};

use super::diagnostics::Roster;
use super::examination::{Examined, examine, examine_with_retention};
use super::{AppliedContracts, RouteVerdict, judge_owing_with_activity};
use crate::refusal;

pub(super) type WitnessExamination = Result<Examined, Checked<RouteVerdict>>;

/// One checked proof and any extra refusals found alongside its verdict.
pub(super) type ExaminedWitness = (WitnessExamination, Vec<Refusal>);

/// Checks `witnesses` in parallel across workers and returns results in input order.
pub(super) fn examine_witnesses(
    witnesses: Vec<Checked<Elaboration>>,
    forms: &[GenericForm],
    selection_witnesses: &[(usize, usize)],
    laws: &[crate::laws::LawJudgment],
    retain_all: bool,
    eager_branch_warnings: bool,
    release_obligations: bool,
    activity: &mut crate::ProofSearchActivity,
) -> Vec<ExaminedWitness> {
    let selection_witness_mask =
        if !retain_all && !forms.is_empty() && !selection_witnesses.is_empty() {
            let mut mask = vec![false; witnesses.len()];
            for &(_, witness_index) in selection_witnesses {
                if let Some(slot) = mask.get_mut(witness_index) {
                    *slot = true;
                }
            }
            mask
        } else {
            Vec::new()
        };
    let entry_machine = MachineId::new(1).expect("1 is nonzero");
    schedule_witnesses(witnesses, activity, |index, witness, local| {
        let mut further = Vec::new();
        let witness_carried = witness
            .as_ref()
            .map(|elaboration| carried_for_witness(elaboration, forms))
            .unwrap_or_default();
        let retain_proofs = retain_all
            || (!forms.is_empty()
                && selection_witness_mask.get(index).copied().unwrap_or(false)
                && witness.as_ref().is_ok_and(|elaboration| {
                    elaboration
                        .tables
                        .machines
                        .get(entry_machine)
                        .is_some_and(|tables| tables.invocations.len() == 1)
                }));
        let retention = if retain_proofs {
            crate::discharge::DischargeRetention::RetainAll
        } else {
            crate::discharge::DischargeRetention::ReleaseProofEvidence {
                seal_operations: false,
                retain_branch_warnings: true,
                eager_branch_warnings,
                release_obligations,
                fact_accounting: crate::FactAccountingMode::Disabled,
            }
        };
        let examined = examine_with_retention(
            witness,
            &witness_carried,
            laws,
            None,
            retention,
            local,
            &mut further,
        );
        (examined, further)
    })
}

fn schedule_witnesses<T: Send>(
    witnesses: Vec<Checked<Elaboration>>,
    activity: &mut crate::ProofSearchActivity,
    examine: impl Fn(usize, Checked<Elaboration>, &mut crate::ProofSearchActivity) -> T + Sync,
) -> Vec<T> {
    let examine_one = |index, witness, parent: &crate::ProofSearchActivity| {
        let mut local = parent.independent_scope();
        let result = examine(index, witness, &mut local);
        (result, local)
    };
    if worker_budget::current_workers() == 1 || witnesses.len() < 2 {
        return witnesses
            .into_iter()
            .enumerate()
            .map(|(index, witness)| {
                let (result, local) = examine_one(index, witness, activity);
                activity.merge(local);
                result
            })
            .collect();
    }
    use worker_budget::prelude::*;
    // Small adapters run in parallel, but large witnesses (such as unstubbed
    // whole-closure conformances) already parallelize internally across their
    // own machines; running large witnesses sequentially avoids multiplying
    // peak checking memory across concurrent closures.
    const LARGE_WITNESS_BLOCKS: usize = 500;
    let witness_blocks = |witness: &Checked<Elaboration>| {
        witness.as_ref().map_or(0, |e| {
            e.module
                .machines
                .iter()
                .map(|machine| machine.blocks.len())
                .sum::<usize>()
        })
    };
    let mut small = Vec::new();
    let mut large = Vec::new();
    for (index, witness) in witnesses.into_iter().enumerate() {
        let blocks = witness_blocks(&witness);
        if blocks >= LARGE_WITNESS_BLOCKS {
            large.push((index, blocks, witness));
        } else {
            small.push((index, blocks, witness));
        }
    }
    if small.len() > 1 && !small.is_sorted_by_key(|(_, blocks, _)| std::cmp::Reverse(*blocks)) {
        small.sort_unstable_by_key(|(_, blocks, _)| std::cmp::Reverse(*blocks));
    }
    let mut results: Vec<_> = if small.len() < 2 {
        small
            .into_iter()
            .map(|(index, _, witness)| (index, examine_one(index, witness, activity)))
            .collect()
    } else {
        small
            .into_par_iter()
            .with_max_len(1)
            .map(|(index, _, witness)| (index, examine_one(index, witness, activity)))
            .collect()
    };
    if large.len() > 1 && !large.is_sorted_by_key(|(_, blocks, _)| std::cmp::Reverse(*blocks)) {
        large.sort_unstable_by_key(|(_, blocks, _)| std::cmp::Reverse(*blocks));
    }
    for (index, _, witness) in large {
        results.push((index, examine_one(index, witness, activity)));
    }
    if results.len() > 1 && !results.is_sorted_by_key(|(index, _)| *index) {
        results.sort_unstable_by_key(|(index, _)| *index);
    }
    results
        .into_iter()
        .map(|(_, (examined, local_activity))| {
            activity.merge(local_activity);
            examined
        })
        .collect()
}

/// Matches each specialized machine in a proof module to checked generic forms
/// with the same template identity. `Carry::new` verifies exact body layout and
/// parameter instantiation before reusing any proof evidence or identity proof.
fn carried_for_witness<'a>(
    witness: &Elaboration,
    forms: &'a [GenericForm],
) -> Vec<crate::Carried<'a>> {
    if forms.is_empty()
        || !witness.module.machines.iter().any(|machine| {
            machine
                .declaration
                .as_ref()
                .is_some_and(|declaration| declaration.specialization.is_some())
        })
    {
        return Vec::new();
    }
    let Some(entry) = MachineId::new(1) else {
        return Vec::new();
    };
    let examined_forms: Vec<_> = forms
        .iter()
        .filter_map(|form| {
            let GenericForm::Examined { examined, .. } = form else {
                return None;
            };
            let generic = &examined.elaboration;
            let declared = generic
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
                })?;
            Some((examined, declared))
        })
        .collect();
    if examined_forms.is_empty() {
        return Vec::new();
    }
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
        for &(examined, declared) in &examined_forms {
            let generic = &examined.elaboration;
            if specialization.template.same_identity_as(
                &witness.module.identities,
                declared,
                &generic.module.identities,
            ) {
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

/// Unsupported machines collected during one check, keeping only the first
/// refusal per machine in order. The first becomes the verdict; the rest are extra.
#[derive(Default)]
pub(super) struct Unsupported(Vec<(MachineId, Refusal)>);

impl Unsupported {
    pub(super) fn note(&mut self, machine: MachineId, refused: Refusal) {
        if self.0.iter().all(|(noted, _)| *noted != machine) {
            self.0.push((machine, refused));
        }
    }

    /// Returns the first refusal and appends the rest to `further`, located via `roster`.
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

/// One checked form of a generic machine, in verdict order.
pub(super) enum GenericForm {
    /// Proved, awaiting its final verdict. `template` names the generic machine.
    Examined {
        template: symbols::SymbolHandle,
        examined: Examined,
    },
    /// Decided early because preparation or checking refused it.
    Decided(Checked<RouteVerdict>),
}

/// Borrowed checked elaboration and proof verdicts reused across Pass 1 and Pass 2.
#[derive(Clone, Copy)]
pub(super) struct CheckedPart<'a> {
    pub(super) elaboration: &'a Elaboration,
    pub(super) discharged: &'a crate::Discharge,
}

/// Borrowed checked generic form paired with its template symbol.
#[derive(Clone, Copy)]
pub(super) struct CheckedForm<'a> {
    pub(super) template: symbols::SymbolHandle,
    pub(super) part: CheckedPart<'a>,
}

/// A closure selection at `selection` paired with its checked conformance
/// proof showing the implementation refines the requirement
/// (`crate::lowering::elaborate_witness`).
pub(super) struct Witnessed<'a> {
    selection: usize,
    part: CheckedPart<'a>,
}

/// Collects checked conformance proofs for selections made by specializations
/// of proved generic machines. Selections without a lowered proof are skipped
/// and checked normally as in any closed machine.
pub(super) fn witnesses<'a>(
    closure: &Elaboration,
    forms: &[GenericForm],
    specializations: &arena::IdTable<MachineId, Option<symbols::SymbolHandle>>,
    selections: &[(usize, usize)],
    examined: &'a [WitnessExamination],
) -> Vec<Witnessed<'a>> {
    if forms.is_empty() || selections.is_empty() {
        return Vec::new();
    }
    let checked_forms: Vec<CheckedForm<'_>> = forms
        .iter()
        .filter_map(|form| match form {
            GenericForm::Examined { template, examined } => Some(CheckedForm {
                template: *template,
                part: CheckedPart {
                    elaboration: &examined.elaboration,
                    discharged: &examined.discharged,
                },
            }),
            GenericForm::Decided(_) => None,
        })
        .collect();
    let checked_witnesses: Vec<Option<CheckedPart<'a>>> = examined
        .iter()
        .map(|entry| match entry {
            Ok(examined) => Some(CheckedPart {
                elaboration: &examined.elaboration,
                discharged: &examined.discharged,
            }),
            Err(_) => None,
        })
        .collect();
    witnesses_from_parts(
        closure,
        &checked_forms,
        specializations,
        selections,
        &checked_witnesses,
    )
}

pub(super) fn witnesses_from_parts<'a>(
    closure: &Elaboration,
    forms: &[CheckedForm<'_>],
    specializations: &arena::IdTable<MachineId, Option<symbols::SymbolHandle>>,
    selections: &[(usize, usize)],
    examined: &[Option<CheckedPart<'a>>],
) -> Vec<Witnessed<'a>> {
    if forms.is_empty() || selections.is_empty() {
        return Vec::new();
    }
    let sorted_templates: Option<Vec<(u32, u32)>> = if forms.len() > 8 {
        let mut templates: Vec<_> = forms
            .iter()
            .map(|form| (form.template.arena_index(), form.template.generation()))
            .collect();
        if templates.len() > 1 && !templates.windows(2).all(|w| w[0] < w[1]) {
            templates.sort_unstable();
            templates.dedup();
        }
        Some(templates)
    } else {
        None
    };
    let mut witnessed = Vec::with_capacity(selections.len());
    for &(selection, witness) in selections {
        let Some(selected) = closure.selections.get(selection) else {
            continue;
        };
        if !specializations
            .get(selected.caller)
            .copied()
            .flatten()
            .is_some_and(|template| match &sorted_templates {
                Some(templates) => templates
                    .binary_search(&(template.arena_index(), template.generation()))
                    .is_ok(),
                None => has_checked_form(forms, template),
            })
        {
            continue;
        }
        let Some(Some(part)) = examined.get(witness).copied() else {
            continue;
        };
        witnessed.push(Witnessed { selection, part });
    }
    witnessed
}

fn has_checked_form(forms: &[CheckedForm<'_>], template: symbols::SymbolHandle) -> bool {
    forms.iter().any(|form| form.template == template)
}

/// Maps each specialized machine in `closure` to the proved generic forms it
/// can reuse proof evidence records from, along with the selected implementation for each
/// machine parameter.
pub(super) fn carried<'a>(
    closure: &Elaboration,
    forms: &'a [GenericForm],
    witnesses: &'a [Witnessed<'a>],
    specializations: &arena::IdTable<MachineId, Option<symbols::SymbolHandle>>,
) -> Vec<crate::Carried<'a>> {
    if forms.is_empty() {
        return Vec::new();
    }
    let checked_forms: Vec<CheckedForm<'a>> = forms
        .iter()
        .filter_map(|form| match form {
            GenericForm::Examined { template, examined } => Some(CheckedForm {
                template: *template,
                part: CheckedPart {
                    elaboration: &examined.elaboration,
                    discharged: &examined.discharged,
                },
            }),
            GenericForm::Decided(_) => None,
        })
        .collect();
    carried_from_parts(closure, &checked_forms, witnesses, specializations)
}

pub(super) fn carried_from_parts<'a>(
    closure: &Elaboration,
    forms: &[CheckedForm<'a>],
    witnesses: &'a [Witnessed<'a>],
    specializations: &arena::IdTable<MachineId, Option<symbols::SymbolHandle>>,
) -> Vec<crate::Carried<'a>> {
    if forms.is_empty() {
        return Vec::new();
    }
    // Build the record-binding lookup once per check form; only instance IDs are copied.
    let forms: Vec<_> = forms
        .iter()
        .map(|form| {
            let mut bindings: Vec<_> = form
                .part
                .elaboration
                .static_schemas
                .iter()
                .flat_map(|schema| &schema.bindings)
                .collect();
            if bindings.len() > 1
                && !bindings.is_sorted_by_key(|binding| {
                    (
                        binding.parameter.arena_index(),
                        binding.parameter.generation(),
                    )
                })
            {
                bindings.sort_unstable_by_key(|binding| {
                    (
                        binding.parameter.arena_index(),
                        binding.parameter.generation(),
                    )
                });
            }
            let mut record_instances: Vec<_> = bindings
                .iter()
                .flat_map(|binding| &binding.members)
                .flat_map(|member| &member.instances)
                .map(|instance| instance.machine)
                .collect();
            if record_instances.len() > 1 && !record_instances.windows(2).all(|w| w[0] < w[1]) {
                record_instances.sort_unstable();
                record_instances.dedup();
            }
            (form.template, form.part, bindings, record_instances)
        })
        .collect();
    if forms.is_empty() {
        return Vec::new();
    }
    let mut forms = forms;
    let indexed_forms = forms.len() > 8;
    if indexed_forms
        && !forms
            .is_sorted_by_key(|(template, _, _, _)| (template.arena_index(), template.generation()))
    {
        forms.sort_by_key(|(template, _, _, _)| (template.arena_index(), template.generation()));
    }
    // Group witnessed selections by caller (stable sort preserves per-caller selection order)
    // so each `(specialization, form)` visits only that specialization's witnessed selections.
    let mut witnesses_by_caller: Vec<_> = witnesses
        .iter()
        .filter_map(|witnessed| {
            closure
                .selections
                .get(witnessed.selection)
                .map(|selected| (selected.caller, selected, witnessed))
        })
        .collect();
    if witnesses_by_caller.len() > 1
        && !witnesses_by_caller.is_sorted_by_key(|(caller, _, _)| *caller)
    {
        witnesses_by_caller.sort_by_key(|(caller, _, _)| *caller);
    }
    let mut carried = Vec::new();
    for (specialization, _) in closure.machines.iter() {
        let Some(Some(template)) = specializations.get(specialization) else {
            continue;
        };
        let witness_start =
            witnesses_by_caller.partition_point(|(caller, _, _)| *caller < specialization);
        let mut candidates = Vec::new();
        let matching_forms = if indexed_forms {
            let key = (template.arena_index(), template.generation());
            let start = forms.partition_point(|(declared, _, _, _)| {
                (declared.arena_index(), declared.generation()) < key
            });
            let end = start
                + forms[start..]
                    .iter()
                    .take_while(|(declared, _, _, _)| *declared == *template)
                    .count();
            &forms[start..end]
        } else {
            &forms[..]
        };
        for (declared, part, bindings, record_instances) in matching_forms {
            if !indexed_forms && *declared != *template {
                continue;
            }
            let generic = part.elaboration;
            let mut selections = Vec::new();
            for &(_, selected, witnessed) in witnesses_by_caller[witness_start..]
                .iter()
                .take_while(|(caller, _, _)| *caller == specialization)
            {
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
                    let mut instances = bindings[start..]
                        .iter()
                        .take_while(|binding| {
                            (
                                binding.parameter.arena_index(),
                                binding.parameter.generation(),
                            ) == parameter
                        })
                        .filter_map(|binding| {
                            binding.instance(
                                record,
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
                        witness: witnessed.part.elaboration,
                        refinement: witnessed.part.discharged,
                    });
                }
            }
            candidates.push(crate::CarriedForm {
                generic,
                found: part.discharged,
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

enum FormIdentityLookupMode {
    Linear,
    StrictlySorted,
    SortedEntries(Vec<((u32, u32), usize)>),
}

struct FormIdentityTableLookup<'a> {
    identities: &'a [terminal_check_tables::mathematics::IdentityTable],
    mode: FormIdentityLookupMode, // Linear for `<= 4` tables, direct binary search if strictly sorted, otherwise an auxiliary sorted `(form, index)` vector.
}

impl<'a> FormIdentityTableLookup<'a> {
    fn new(identities: &'a [terminal_check_tables::mathematics::IdentityTable]) -> Self {
        let mode = if identities.len() <= 4 {
            FormIdentityLookupMode::Linear
        } else if identities
            .windows(2)
            .all(|pair| pair[0].form < pair[1].form)
        {
            FormIdentityLookupMode::StrictlySorted
        } else {
            let mut entries: Vec<((u32, u32), usize)> = identities
                .iter()
                .enumerate()
                .map(|(table_index, table)| (table.form, table_index))
                .collect();
            entries.sort_unstable();
            FormIdentityLookupMode::SortedEntries(entries)
        };
        Self { identities, mode }
    }

    fn find(
        &self,
        declaration: usize,
        position: usize,
    ) -> Option<&'a terminal_check_tables::mathematics::IdentityTable> {
        let key = (
            u32::try_from(declaration).ok()?,
            u32::try_from(position).ok()?,
        );
        match &self.mode {
            FormIdentityLookupMode::Linear => {
                self.identities.iter().find(|table| table.form == key)
            }
            FormIdentityLookupMode::StrictlySorted => self
                .identities
                .binary_search_by_key(&key, |table| table.form)
                .ok()
                .map(|table_index| &self.identities[table_index]),
            FormIdentityLookupMode::SortedEntries(entries) => {
                let start = entries.partition_point(|&(form, _)| form < key);
                entries
                    .get(start)
                    .filter(|&&(form, _)| form == key)
                    .map(|&(_, table_index)| &self.identities[table_index])
            }
        }
    }
}

/// Checks the generic forms of `templates` and every generic machine they apply,
/// in discovery order.
///
/// Applied generic helpers keep their real bodies in the same form so ordinary
/// lowering and verdicts check every call, tail transfer, and ranking edge.
/// Independent forms still check each declaration universally; only abstract
/// requirements defer body proof checks to implementation conformance proofs.
pub(super) fn examine_generic_forms(
    forms: Vec<terminal_check_tables::compilation::GenericForms>,
    laws: &[crate::laws::LawJudgment],
    identities: &[terminal_check_tables::mathematics::IdentityTable],
    activity: &mut crate::ProofSearchActivity,
    further: &mut Vec<Refusal>,
) -> Vec<GenericForm> {
    let count = forms.len();
    let identity_lookup = FormIdentityTableLookup::new(identities);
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
                let table = identity_lookup.find(declaration, position);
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
        let mut examined = Vec::new();
        for (declaration, form) in forms.into_iter().enumerate() {
            let mut local = activity.independent_scope();
            examined.extend(examine_one(declaration, form, &mut local, further));
            activity.merge(local);
        }
        return examined;
    }
    // Start the largest generic forms first across one work-stealing pass so
    // heavy templates overlap instead of stalling behind batch barriers, then
    // restore declaration order for budget accounting, refusals, and verdicts.
    use worker_budget::prelude::*;
    let mut scheduled: Vec<_> = forms.into_iter().enumerate().collect();
    scheduled.sort_by_cached_key(|(_, form)| {
        std::cmp::Reverse(form.forms.as_ref().map_or(0, |forms| {
            forms
                .iter()
                .flat_map(|elaboration| elaboration.module.machines.iter())
                .map(|machine| machine.blocks.len())
                .sum::<usize>()
        }))
    });
    let mut results: Vec<_> = scheduled
        .into_par_iter()
        .with_max_len(1)
        .map(|(declaration, form)| {
            let mut local = activity.independent_scope();
            let mut refusals = Vec::new();
            let result = examine_one(declaration, form, &mut local, &mut refusals);
            (declaration, result, local, refusals)
        })
        .collect();
    results.sort_unstable_by_key(|(declaration, ..)| *declaration);
    let mut examined = Vec::new();
    for (_, result, local, refusals) in results {
        activity.merge(local);
        further.extend(refusals);
        examined.extend(result);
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
                        |_, _, local| {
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

    /// Keeps the first refusal per machine in check order; the first becomes the
    /// verdict and the rest are appended to `further`.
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
