// Close the synchronous-entry part of a selected registrar's public
// contract only for a sealed installation with exact helper selections.
// Operand permissions and target-specific installation admission are separate.
use semantic_vocabulary::MachineId;
use terminal_psi::{
    CheckedBoundaryExecution, StructuralAccess, StructuralArgument, StructuralMultiplicity,
    StructuralParameterDeclaration, TerminalModule,
};

pub(super) fn checked(
    module: &TerminalModule,
    header: &terminal_psi::BoundaryMachineDeclaration,
    provider: MachineId,
) -> bool {
    let Some(body) = module.machine(provider) else {
        return false;
    };
    if header.declaration.as_ref().map(|decl| decl.execution)
        != Some(CheckedBoundaryExecution::Provider)
        || header.published_synchronous_entries.len() != 2
        || header.published_synchronous_entries[0] == header.published_synchronous_entries[1]
        || body.published_synchronous_entries != header.published_synchronous_entries
        || !body.module_invocations().all(|call| {
            module
                .machine(call.inputs.callee)
                .is_some_and(|callee| callee.published_synchronous_entries.is_empty())
        })
    {
        return false;
    }
    let mut found = false;
    for call in body.boundary_invocations() {
        let Some(installer) = module.boundary_machine(call.boundary) else {
            return false;
        };
        let sealed = installer.declaration.as_ref().map(|decl| decl.execution)
            == Some(CheckedBoundaryExecution::StaticInterruptInstall);
        if !sealed && installer.published_synchronous_entries.is_empty() {
            continue;
        }
        let semantic_vocabulary::InvocationSite::Operation(site) = call.site else {
            return false;
        };
        let structural_arguments = call.structural_arguments;
        if !sealed
            || !call.arguments.is_empty()
            || installer.published_synchronous_entries != header.published_synchronous_entries
        {
            return false;
        }
        // The validator receives a shared reborrow of the table. Only work
        // receives the optional state, after the shared context.
        let mut roles = [false; 3];
        for selection in module
            .interfaces
            .callback_applications
            .iter()
            .filter(|row| row.registrar_machine == provider && row.registrar == site)
        {
            let ordinal = selection.static_machine_ordinal;
            if !(1..=3).contains(&ordinal)
                || std::mem::replace(&mut roles[ordinal as usize - 1], true)
            {
                return false;
            }
            let mut candidates = module.machines.iter().filter(|machine| {
                machine.declaration.as_ref().is_some_and(|decl| {
                    decl.same_identity_as(&module.identities, &selection.body, &module.identities)
                })
            });
            let (Some(helper), None) = (candidates.next(), candidates.next()) else {
                return false;
            };
            if !crate::borrowed_storage::matches_helper_contract(module, selection, helper)
                || !helper.parameters.is_empty()
                || !helper_inputs_match(
                    ordinal,
                    &helper.structural_parameters,
                    &installer.structural_parameters,
                    structural_arguments,
                )
            {
                return false;
            }
        }
        if roles != [true; 3] {
            return false;
        }
        found = true;
    }
    found
}

fn helper_inputs_match(
    ordinal: u32,
    parameters: &[StructuralParameterDeclaration],
    formals: &[StructuralParameterDeclaration],
    actuals: &[StructuralArgument],
) -> bool {
    if !matches!(actuals.len(), 6 | 7) || formals.len() != actuals.len() {
        return false;
    }
    match ordinal {
        1 => matches!(parameters, [table] if table.access == StructuralAccess::SharedBorrow
            && table.structural_type == formals[0].structural_type),
        2 => {
            parameters.len() == actuals.len() - 5
                && parameters[0].access == StructuralAccess::SharedBorrow
                && (parameters.len() == 1
                    || parameters[1].access == StructuralAccess::MutableBorrow)
                && parameters.iter().zip(&formals[5..]).zip(&actuals[5..]).all(
                    |((param, formal), actual)| {
                        param.structural_type == formal.structural_type
                            && param.access == formal.access
                            && param.access == actual.access
                    },
                )
        }
        3 => matches!(parameters, [ack] if ack.access == StructuralAccess::Owned
            && ack.multiplicity == StructuralMultiplicity::Linear),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use StructuralAccess::{MutableBorrow, SharedBorrow};
    use semantic_vocabulary::{PlaceId, StructuralTypeId};

    #[test]
    fn only_work_receives_the_exclusive_state() {
        let modes = [
            MutableBorrow,
            MutableBorrow,
            SharedBorrow,
            MutableBorrow,
            SharedBorrow,
            SharedBorrow,
            MutableBorrow,
        ];
        let formals = modes
            .iter()
            .enumerate()
            .map(|(index, &access)| StructuralParameterDeclaration {
                place: PlaceId::new(index as u64 + 1).unwrap(),
                position: index as u32,
                structural_type: StructuralTypeId::new(index as u64 + 1).unwrap(),
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            })
            .collect::<Vec<_>>();
        let mut actuals = formals
            .iter()
            .map(|p| StructuralArgument::whole(p.place, p.access))
            .collect::<Vec<_>>();
        let work = &formals[5..];
        assert!(helper_inputs_match(2, work, &formals, &actuals));
        assert!(helper_inputs_match(
            2,
            &work[..1],
            &formals[..6],
            &actuals[..6]
        ));
        assert!(!helper_inputs_match(2, &work[..1], &formals, &actuals));
        assert!(!helper_inputs_match(1, work, &formals, &actuals));
        assert!(!helper_inputs_match(3, work, &formals, &actuals));
        let mut wrong = work.to_vec();
        wrong[1].structural_type = formals[0].structural_type;
        assert!(!helper_inputs_match(2, &wrong, &formals, &actuals));
        actuals[6].access = SharedBorrow;
        assert!(!helper_inputs_match(2, work, &formals, &actuals));
    }
}
