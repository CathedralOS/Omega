// Validates that move and leaf-copy results only claim structural domains their
// source still holds at the transfer point.

//! A saved transfer may only keep the domains its source still holds.
//!
//! A move or leaf copy names the domains its result carries. The declared
//! contract of the source place says what the place held when it was
//! introduced, but a call or store before the transfer can take a domain
//! away: a boundary call with external reach clears the grants of a
//! caller-owned record. Ingress therefore analyzes the transfer's machine up
//! to the transfer and requires the result's domains to follow from what the
//! source holds there. A domain the source at that point lacks may only appear on
//! the result when no prerequisite it is missing has establishment routes,
//! because only those routes may establish such a prerequisite.

use super::*;

/// Refuses a move or leaf copy whose result claims domains its source no
/// longer holds just before the transfer. Other operations pass unchanged.
pub fn validate_transfer_source_memberships(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), &'static str> {
    let module = analyses.module();
    let Some(result) = operation.result.structural() else {
        return Ok(());
    };
    let Some((source, path, leaf_copy)) = (match &operation.kind {
        OperationKind::MoveStructuralValue { source } => {
            Some((source.place, source.path.as_slice(), false))
        }
        // A copy without domains carries nothing the source must still hold.
        OperationKind::StructuralLeafCopy { source, path }
            if !result.qualifications.is_empty() || !result.projected_qualifications.is_empty() =>
        {
            Some((*source, path.as_slice(), true))
        }
        _ => None,
    }) else {
        return Ok(());
    };
    let position = machine
        .blocks
        .iter()
        .find_map(|block| {
            let ordinal = block
                .operations
                .iter()
                .position(|candidate| candidate.id == operation.id)?;
            u32::try_from(ordinal)
                .ok()
                .map(|ordinal| (block.id, ordinal))
        })
        .ok_or("value transfer position is absent")?;
    let types = &module.types.structural_types;
    let domains = &module.types.structural_domains;
    let rows = analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [machine.id])
        .map_err(|_| "value transfer source has no descriptor closure")?;
    let mut analysis = analyses.analysis(DescriptorSlotKind::BorrowedStorage, &rows);
    let mut current = selected_payload_contract(
        PayloadSchema { types, domains },
        &mut analysis,
        rows.view().find(machine.id),
        PayloadSelection {
            identity: machine.id,
            position,
            root: source,
            path,
        },
        &|place| terminal_payload_contract(machine, place),
    )?;
    if leaf_copy {
        current = current
            .presented(types, domains, result.structural_type)
            .ok_or("leaf copy memberships do not follow from every current payload source")?;
    } else if current.carrier != result.structural_type {
        let live = crate::structural_qualifications::Memberships {
            whole: current.qualifications,
            projected: current.projected_qualifications,
        };
        if analyses.package_sites()?.moved_owner_carries_indexed(
            module,
            Some(analyses.types()),
            machine,
            operation,
            current.carrier,
            &live,
        ) {
            return Ok(());
        }
        return Err("value transfer source currently holds another carrier");
    }
    let additions = result
        .qualifications
        .iter()
        .map(|domain| (&[][..], domain))
        .chain(
            result
                .projected_qualifications
                .iter()
                .map(|row| (row.path.as_ref(), &row.domain)),
        );
    let mut pending_routed = Vec::new();
    let mut selected_supplied = Vec::new();
    let has_empty_projected = current
        .projected_qualifications
        .iter()
        .any(|row| row.path.is_empty());
    for (add_path, domain) in additions {
        let declaration = module
            .structural_domain(*domain)
            .ok_or("value transfer domain is absent")?;
        let supplied: &[semantic_vocabulary::StructuralDomainId] = if add_path.is_empty()
            && !has_empty_projected
        {
            &current.qualifications
        } else {
            selected_supplied.clear();
            if add_path.is_empty() {
                selected_supplied.extend_from_slice(&current.qualifications);
            }
            for row in &current.projected_qualifications {
                if terminal_psi::StructuralPathQualification::selected_suffix(&row.path, add_path)
                    .is_some_and(<[_]>::is_empty)
                {
                    selected_supplied.push(row.domain);
                }
            }
            &selected_supplied
        };
        let missing = declaration
            .missing_membership_requirements(domains, supplied)
            .ok_or("value transfer has unknown prerequisites")?;
        for row in missing {
            if row.establishment_routes.is_some() {
                pending_routed.push((add_path, row.id));
            }
        }
    }
    if !pending_routed.is_empty() {
        let root_type = machine
            .structural_place_type(source)
            .ok_or("value transfer cannot establish unsupplied routed prerequisites")?;
        let type_index = analyses.types();
        let mut tests = Vec::with_capacity(pending_routed.len());
        let mut full_path = path.to_vec();
        let base_len = full_path.len();
        for (add_path, domain) in pending_routed {
            full_path.truncate(base_len);
            full_path.extend_from_slice(add_path);
            let place = type_index
                .descriptor_location(source, root_type, &full_path, None)
                .ok_or("value transfer cannot establish unsupplied routed prerequisites")?;
            tests.push(crate::membership_facts::MembershipTest {
                position,
                subject: crate::membership_facts::TestedMembership::Structural { place, domain },
            });
        }
        let proved = crate::membership_facts::test_memberships_in(analyses, machine.id, &tests)
            .map_err(|_| "value transfer cannot establish unsupplied routed prerequisites")?;
        if !proved.into_iter().all(|ok| ok) {
            return Err("value transfer cannot establish unsupplied routed prerequisites");
        }
    }
    Ok(())
}
