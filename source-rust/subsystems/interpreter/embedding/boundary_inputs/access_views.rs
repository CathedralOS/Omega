use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::storage::runtime_rows::RuntimeRows;
use semantic_vocabulary::{MachineId, StructuralDomainId, StructuralTypeId};
use terminal_psi::{StructuralAccess, TerminalAccessViewInput, TerminalModule};

pub use terminal_semantics::entry_values::TerminalAccessViewEstablishment;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AccessViewOccurrence {
    pub(crate) ram: Option<crate::storage::reference::AccessReference>,
    pub(crate) view: StructuralRuntimePlace,
    pub(crate) referent: StructuralRuntimePlace,
    pub(crate) structural_type: StructuralTypeId,
    pub(crate) qualifications: Vec<StructuralDomainId>,
}

const fn exclusive(access: StructuralAccess) -> bool {
    matches!(access, terminal_psi::exclusive_borrow_pair_pattern!())
}

fn overlaps(left: &StructuralRuntimePlace, right: &StructuralRuntimePlace) -> bool {
    left.opaque_identity == right.opaque_identity
        && (left.path.starts_with(&right.path) || right.path.starts_with(&left.path))
}

fn overlaps_place_and_value(
    left: &StructuralRuntimePlace,
    right: &TerminalStructuralValue,
) -> bool {
    left.opaque_identity == right.opaque_identity
        && (left.path.starts_with(&right.path) || right.path.starts_with(&left.path))
}

fn same_place_and_value(left: &StructuralRuntimePlace, right: &TerminalStructuralValue) -> bool {
    left.opaque_identity == right.opaque_identity && left.path == right.path
}

fn input_parameter<'module>(
    module: &'module TerminalModule,
    row: &TerminalAccessViewInput,
) -> Result<&'module terminal_psi::StructuralParameterDeclaration, TerminalInterpretError> {
    terminal_semantics::access_view_input_parameter(module, row)
        .map_err(TerminalInterpretError::AccessViewInput)
}

pub(crate) fn establish_access_view_inputs(
    module: &TerminalModule,
    entry: MachineId,
    establishments: &[TerminalAccessViewEstablishment],
    structural_arguments: &[TerminalStructuralValue],
) -> Result<crate::SortedIdMap<TerminalAccessViewInput, AccessViewOccurrence>, TerminalInterpretError>
{
    let entry_rows = module
        .access
        .access_view_inputs
        .iter()
        .filter(|row| row.machine == entry)
        .map(|row| input_parameter(module, row).map(|parameter| (row, parameter)))
        .collect::<Result<Vec<_>, _>>()?;
    if entry_rows.is_empty() && establishments.is_empty() {
        return Ok(crate::SortedIdMap::new());
    }
    let expected_inputs: crate::SortedIdSet<&TerminalAccessViewInput> =
        entry_rows.iter().map(|(row, _)| *row).collect();
    let mut establishment_by_input: crate::SortedIdMap<
        &TerminalAccessViewInput,
        &TerminalAccessViewEstablishment,
    > = crate::SortedIdMap::new();
    for establishment in establishments {
        if !expected_inputs.contains(&&establishment.input) {
            return Err(
                TerminalInterpretError::AccessViewInputEstablishmentUnexpected {
                    machine: establishment.input.machine,
                    position: establishment.input.position,
                },
            );
        }
        if establishment_by_input
            .insert(&establishment.input, establishment)
            .is_some()
        {
            return Err(
                TerminalInterpretError::AccessViewInputEstablishmentDuplicate {
                    machine: establishment.input.machine,
                    position: establishment.input.position,
                },
            );
        }
        let referent = &establishment.referent;
        terminal_semantics::validate_access_view_referent(
            module,
            referent.structural_type,
            &referent.path,
            &referent.qualifications,
        )
        .map_err(|error| match error {
            terminal_semantics::AccessViewReferentError::QualificationsNonCanonical => {
                TerminalInterpretError::StructuralQualificationsNonCanonical
            }
            error => TerminalInterpretError::AccessViewReferent(error),
        })?;
    }
    let entry_machine = if entry_rows.is_empty() {
        None
    } else {
        Some(module.machine(entry).ok_or(malformed())?)
    };
    let mut occurrences: crate::SortedIdMap<TerminalAccessViewInput, AccessViewOccurrence> =
        crate::SortedIdMap::new();
    for (row, parameter) in entry_rows {
        let Some(&establishment) = establishment_by_input.get(&row) else {
            return Err(TerminalInterpretError::AccessViewInputsRequireCustody);
        };
        let referent = StructuralRuntimePlace::from(&establishment.referent);
        for (previous_row, previous) in &occurrences {
            if (exclusive(row.access) || exclusive(previous_row.access))
                && overlaps(&referent, &previous.referent)
            {
                return Err(
                    TerminalInterpretError::AccessViewInputEstablishmentAliasing(
                        establishment.referent.opaque_identity,
                    ),
                );
            }
        }
        let view = structural_arguments
            .get(row.runtime_position as usize)
            .filter(|view| view.structural_type == parameter.structural_type)
            .ok_or(malformed())?;
        if occurrences.iter().any(|(previous_row, previous)| {
            same_place_and_value(&previous.view, view)
                && (previous.referent != referent
                    || previous.structural_type != establishment.referent.structural_type
                    || previous.qualifications != establishment.referent.qualifications
                    || previous_row.view_identity != row.view_identity
                    || previous_row.policy_identity != row.policy_identity
                    || previous_row.policy_plan_machine_identity
                        != row.policy_plan_machine_identity
                    || previous_row.schema_identity != row.schema_identity
                    || previous_row.placement_commitment != row.placement_commitment
                    || previous_row.placement_report_fingerprint
                        != row.placement_report_fingerprint)
        }) {
            return Err(
                TerminalInterpretError::AccessViewInputEstablishmentAliasing(view.opaque_identity),
            );
        }
        let entry_machine = entry_machine.ok_or(malformed())?;
        if structural_arguments
            .iter()
            .zip(&entry_machine.structural_parameters)
            .enumerate()
            .filter(|(position, _)| *position != row.runtime_position as usize)
            .any(|(_, (argument, formal))| {
                (exclusive(row.access)
                    || exclusive(formal.access)
                    || formal.access == StructuralAccess::Owned)
                    && overlaps_place_and_value(&referent, argument)
            })
        {
            return Err(
                TerminalInterpretError::AccessViewInputEstablishmentAliasing(
                    establishment.referent.opaque_identity,
                ),
            );
        }
        if occurrences
            .insert(
                row.clone(),
                AccessViewOccurrence {
                    ram: None,
                    view: StructuralRuntimePlace::from(view),
                    referent,
                    structural_type: establishment.referent.structural_type,
                    qualifications: establishment.referent.qualifications.clone(),
                },
            )
            .is_some()
        {
            return Err(malformed());
        }
    }
    Ok(occurrences)
}

impl crate::engine::execution::TerminalExecution<'_> {
    pub(crate) fn bind_call_access_views(
        &self,
        callee: MachineId,
        arguments: &[terminal_psi::StructuralArgument],
        values: &RuntimeRows<semantic_vocabulary::PlaceId, TerminalStructuralValue>,
    ) -> Result<
        crate::SortedIdMap<TerminalAccessViewInput, AccessViewOccurrence>,
        TerminalInterpretError,
    > {
        let module = &self.program.catalogs;
        if module.access.access_view_inputs.is_empty() {
            return Ok(crate::SortedIdMap::new());
        }
        let callee_machine = module.machine(callee);
        let mut bound: crate::SortedIdMap<TerminalAccessViewInput, AccessViewOccurrence> =
            crate::SortedIdMap::new();
        for row in module
            .access
            .access_view_inputs
            .iter()
            .filter(|row| row.machine == callee)
        {
            let parameter = input_parameter(module, row)?;
            let argument = arguments
                .get(row.runtime_position as usize)
                .ok_or(malformed())?;
            let (resolved, ram) = self.resolve_live_access_projection(argument)?;
            let presented = values.get(&parameter.place).ok_or(malformed())?;
            if argument.access != row.access
                || presented.structural_type != parameter.structural_type
            {
                return Err(malformed());
            }
            let occurrence = if let Some(mut ram) = ram {
                self.validate_access_backing(&ram)?;
                let plan = module
                    .access
                    .access_view_plans
                    .iter()
                    .find(|plan| plan.carrier == ram.carrier())
                    .ok_or(malformed())?;
                if ram.selected_field.is_some()
                    || ram.presentation != resolved
                    || ram.carrier() != parameter.structural_type
                    || !crate::storage::reference::access_covers(ram.access, row.access)
                    || (
                        row.view_identity,
                        row.policy_identity,
                        row.policy_plan_machine_identity,
                        row.schema_identity,
                        row.placement_commitment,
                        row.placement_report_fingerprint,
                    ) != (
                        plan.view_identity,
                        plan.policy_identity,
                        plan.policy_plan_machine_identity,
                        plan.schema_identity,
                        plan.placement.content_interpretation().commitment(),
                        plan.placement.identity().compatibility_fingerprint(),
                    )
                {
                    return Err(malformed());
                }
                ram.access = row.access;
                ram.presentation = presented.clone();
                AccessViewOccurrence {
                    view: StructuralRuntimePlace::from(presented),
                    referent: StructuralRuntimePlace::from(&ram.source),
                    structural_type: ram.source.structural_type,
                    qualifications: ram.source.qualifications.clone(),
                    ram: Some(ram),
                }
            } else {
                let source = self
                    .access_view_occurrences
                    .iter()
                    .find(|(source, occurrence)| {
                        same_place_and_value(&occurrence.view, &resolved)
                            && source.view_identity == row.view_identity
                            && source.policy_identity == row.policy_identity
                            && source.policy_plan_machine_identity
                                == row.policy_plan_machine_identity
                            && source.schema_identity == row.schema_identity
                            && source.placement_commitment == row.placement_commitment
                            && source.placement_report_fingerprint
                                == row.placement_report_fingerprint
                            && match (source.access, row.access) {
                                (
                                    StructuralAccess::MutableBorrow,
                                    StructuralAccess::SharedBorrow
                                    | StructuralAccess::MutableBorrow
                                    | StructuralAccess::WriteOnlyBorrow,
                                ) => true,
                                (left, right) => left == right,
                            }
                    })
                    .ok_or(TerminalInterpretError::AccessViewInputsRequireCustody)?;
                let mut occurrence = source.1.clone();
                occurrence.view = StructuralRuntimePlace::from(presented);
                if let Some(ram) = &mut occurrence.ram {
                    self.validate_access_backing(ram)?;
                    if !crate::storage::reference::access_covers(ram.access, row.access) {
                        return Err(malformed());
                    }
                    ram.access = row.access;
                    ram.presentation = presented.clone();
                }
                occurrence
            };
            for (other_row, other) in &bound {
                if (exclusive(row.access) || exclusive(other_row.access))
                    && overlaps(&occurrence.referent, &other.referent)
                {
                    return Err(
                        TerminalInterpretError::AccessViewInputEstablishmentAliasing(
                            occurrence.referent.opaque_identity,
                        ),
                    );
                }
            }
            if let Some(machine) = callee_machine
                && values.iter().any(|(place, value)| {
                    *place != parameter.place
                        && machine
                            .structural_parameters
                            .iter()
                            .find(|formal| formal.place == *place)
                            .is_some_and(|formal| {
                                (exclusive(row.access)
                                    || exclusive(formal.access)
                                    || formal.access == StructuralAccess::Owned)
                                    && overlaps_place_and_value(&occurrence.referent, value)
                            })
                })
            {
                return Err(
                    TerminalInterpretError::AccessViewInputEstablishmentAliasing(
                        occurrence.referent.opaque_identity,
                    ),
                );
            }
            bound.insert(row.clone(), occurrence);
        }
        Ok(bound)
    }
}
