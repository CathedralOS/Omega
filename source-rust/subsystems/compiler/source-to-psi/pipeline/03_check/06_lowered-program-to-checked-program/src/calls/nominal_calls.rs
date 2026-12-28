// Authenticates open nominal call-type correspondence (`nominal_types` and
// `nominal_calls`) across direct and tail-call sites before call contracts are used.

use crate::{Elaboration, refusal};
use semantic_vocabulary::{
    MachineId, StructuralDomainId, StructuralTypeId, TargetMachineCallable, ValueId,
};
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::generic_calls::CallTypePosition;
use terminal_psi::{CallSite, TerminalMachine};

pub(crate) fn validate(elaboration: &Elaboration) -> Checked<()> {
    if elaboration.nominal_types.is_empty() && elaboration.nominal_calls.is_empty() {
        return Ok(());
    }
    let module = &elaboration.module;
    if module
        .machines
        .windows(2)
        .any(|pair| pair[0].id >= pair[1].id)
    {
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            MachineId::new(1).expect("one is nonzero"),
            Construct::Machine,
            "nominal calls require an ordered machine roster",
        ));
    }
    let rows = &elaboration.nominal_calls;
    if elaboration
        .nominal_types
        .windows(2)
        .any(|pair| pair[0] >= pair[1])
    {
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            MachineId::new(1).expect("one is nonzero"),
            Construct::Machine,
            "nominal input types are not uniquely ordered",
        ));
    }
    if rows.windows(2).any(|pair| pair[0].key() >= pair[1].key()) {
        let row = &rows[0];
        return Err(fault(
            row.caller,
            row.site,
            "nominal call correspondence is duplicated or unordered",
        ));
    }
    for (owner, storage) in &elaboration.nominal_types {
        let machine = usize::try_from(owner.get() - 1)
            .ok()
            .and_then(|slot| module.machines.get(slot))
            .filter(|candidate| candidate.id == *owner)
            .or_else(|| {
                module
                    .machines
                    .binary_search_by_key(owner, |candidate| candidate.id)
                    .ok()
                    .and_then(|position| module.machines.get(position))
            });
        let valid = machine.is_some_and(|machine| {
            (machine
                .structural_parameters
                .iter()
                .any(|formal| formal.structural_type == *storage)
                || machine
                    .result
                    .structural()
                    .is_some_and(|result| result.structural_type == *storage))
                && elaboration
                    .value_parameters
                    .get(*owner)
                    .is_some_and(|count| *count > 0)
        });
        if !valid {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                *owner,
                Construct::Machine,
                "internal compiler error: named type table has no const-dependent parameter or result",
            ));
        }
    }
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let mut observed = 0;
    for caller in &module.machines {
        let caller_rows_start = rows.partition_point(|row| row.caller < caller.id);
        let caller_rows_end = caller_rows_start
            + rows[caller_rows_start..].partition_point(|row| row.caller == caller.id);
        let caller_rows = &rows[caller_rows_start..caller_rows_end];
        let mut caller_has_record_index_compat: Option<bool> = None;
        for operation in caller.operations() {
            let Some(call) = operation.declared_invocation() else {
                continue;
            };
            let TargetMachineCallable::Machine(callee) = call.callee else {
                continue;
            };
            let site = CallSite::Operation(operation.id);
            let callee = module
                .machine(callee)
                .ok_or_else(|| fault(caller.id, site, "nominal call has no exact callee"))?;
            let result = operation
                .result
                .as_structural()
                .map(|result_type| ResultType {
                    storage: result_type.structural_type,
                    multiplicity: result_type.multiplicity,
                    qualifications: &result_type.qualifications,
                    projected: &result_type.projected_qualifications,
                });
            observed += NominalSite {
                caller,
                site,
                callee,
                arguments: call.arguments,
                structural: call.structural_arguments,
                result,
            }
            .validate(
                elaboration,
                &type_index,
                caller_rows,
                &mut caller_has_record_index_compat,
            )?;
        }
        let mut tails = None;
        for formation in &caller.call_formations {
            let (CallSite::Edge(edge), Some(callee)) = (formation.site, formation.tail_callee)
            else {
                continue;
            };
            let tails =
                tails.get_or_insert_with(|| super::call_contracts::TailCallSites::new(caller));
            let call = super::call_contracts::tail_call(
                module,
                &elaboration.nominal_calls,
                tails,
                callee,
                edge,
            )?;
            let result = caller.result.structural().map(|result_type| ResultType {
                storage: result_type.structural_type,
                multiplicity: result_type.multiplicity,
                qualifications: &result_type.qualifications,
                projected: &result_type.projected_qualifications,
            });
            observed += NominalSite {
                caller,
                site: formation.site,
                callee: call.callee,
                arguments: call.arguments,
                structural: call.structural_arguments,
                result,
            }
            .validate(
                elaboration,
                &type_index,
                caller_rows,
                &mut caller_has_record_index_compat,
            )?;
        }
    }
    // Every emitted `nominal_calls` row must match an actual call or tail-call
    // site; any leftover row would be an unverified correspondence entry.
    if observed != rows.len() {
        let row = &rows[0];
        return Err(fault(
            row.caller,
            row.site,
            "nominal type correspondence has no emitted call position",
        ));
    }
    Ok(())
}

fn fault(machine: MachineId, site: CallSite, detail: &str) -> terminal_check_tables::Refusal {
    refusal(RefusalReason::ForeignIdentity, machine, site.into(), detail)
}

struct ResultType<'a> {
    storage: StructuralTypeId,
    multiplicity: terminal_psi::StructuralMultiplicity,
    qualifications: &'a [StructuralDomainId],
    projected: &'a [terminal_psi::StructuralPathQualification],
}

/// The actual operands and result of one emitted invocation, including a jump
/// to a member whose activation reuses the caller’s frame.
struct NominalSite<'a> {
    caller: &'a TerminalMachine,
    site: CallSite,
    callee: &'a TerminalMachine,
    arguments: &'a [ValueId],
    structural: &'a [terminal_psi::StructuralArgument],
    result: Option<ResultType<'a>>,
}

impl NominalSite<'_> {
    fn validate(
        &self,
        elaboration: &Elaboration,
        type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
        caller_rows: &[terminal_psi::generic_calls::NominalCallType],
        caller_has_record_index_compat: &mut Option<bool>,
    ) -> Checked<usize> {
        let site_rows_start = caller_rows.partition_point(|row| row.site < self.site);
        let site_rows_end = site_rows_start
            + caller_rows[site_rows_start..].partition_point(|row| row.site == self.site);
        let site_rows = &caller_rows[site_rows_start..site_rows_end];
        let callee_types_start = elaboration
            .nominal_types
            .partition_point(|(owner, _)| *owner < self.callee.id);
        let callee_types_end = callee_types_start
            + elaboration.nominal_types[callee_types_start..]
                .partition_point(|(owner, _)| *owner == self.callee.id);
        let callee_types = &elaboration.nominal_types[callee_types_start..callee_types_end];
        if callee_types.is_empty() && site_rows.is_empty() {
            return Ok(0);
        }
        let module = &elaboration.module;
        let failure = |detail| fault(self.caller.id, self.site, detail);
        let parameters =
            self.callee
                .structural_parameters
                .iter()
                .enumerate()
                .map(|(index, formal)| {
                    let actual = self.structural.get(index);
                    let value_type = actual.and_then(|argument| {
                        let root = self.caller.structural_place_type(argument.place)?;
                        terminal_semantics::runtime_structural_path_tip(
                            type_index,
                            root,
                            &argument.path,
                        )
                    });
                    (
                        CallTypePosition::Parameter(index as u32),
                        value_type.map(|value_type| value_type.id),
                        formal.structural_type,
                        actual.is_some_and(|arg| arg.access == formal.access),
                    )
                });
        let result = self.callee.result.structural().map(|formal| {
            let actual = self.result.as_ref();
            (
                CallTypePosition::Result,
                actual.map(|result_type| result_type.storage),
                formal.structural_type,
                actual.is_some_and(|result_type| {
                    result_type.multiplicity == formal.multiplicity
                        && result_type.qualifications == formal.qualifications
                        && result_type.projected == formal.projected_qualifications
                }),
            )
        });
        let valid_key = |key| {
            module.identities.text(key).is_some_and(|text| {
                application_identity::type_identity::validate_source_type_description(text).is_ok()
            })
        };
        let mut observed = 0;
        for (position, actual, formal, presentation_matches) in parameters.chain(result) {
            let required = callee_types
                .binary_search_by_key(&formal, |(_, storage)| *storage)
                .is_ok();
            let Ok(index) = site_rows.binary_search_by_key(&position, |row| row.position) else {
                if required {
                    return Err(failure(
                        "nominal call type has no complete type correspondence",
                    ));
                }
                continue;
            };
            let row = &site_rows[index];
            let count = elaboration
                .value_parameters
                .get(self.callee.id)
                .copied()
                .unwrap_or(0);
            let start = self
                .callee
                .parameters
                .len()
                .checked_sub(count)
                .ok_or_else(|| failure("nominal const input count exceeds the callee"))?;
            let missing_compat = row.same_family_transport
                && !*caller_has_record_index_compat.get_or_insert_with(|| {
                    elaboration
                        .tables
                        .machines
                        .get(self.caller.id)
                        .is_some_and(|tables| {
                            tables.obligations.iter().any(|(_, obligation)| {
                                matches!(
                                    obligation.kind,
                                    terminal_check_tables::obligations::ObligationKind::RecordIndexCompatibility { .. }
                                )
                            })
                        })
                });
            if !required
                || row.callee != self.callee.id
                || row.expected != formal
                || actual != Some(row.actual)
                || !presentation_matches
                || row
                    .const_arguments
                    .iter()
                    .any(|binding| (binding.parameter as usize) < start)
                || !valid_key(row.actual_application)
                || !valid_key(row.expected_application)
                || !terminal_semantics::calls::nominal_call_type_matches(
                    module,
                    self.caller,
                    self.callee,
                    self.arguments,
                    row,
                )
                || missing_compat
            {
                return Err(failure(
                    "nominal call type changed its complete type or const actuals",
                ));
            }
            observed += 1;
        }
        Ok(observed)
    }
}
