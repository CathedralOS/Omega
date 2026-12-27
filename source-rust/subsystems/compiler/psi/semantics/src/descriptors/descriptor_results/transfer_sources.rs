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

pub fn is_same_owned_static_move(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> bool {
    let module = analyses.module();
    let Some(result) = operation.result.structural() else {
        return false;
    };
    let OperationKind::MoveStructuralValue { source } = &operation.kind else {
        return false;
    };
    source.access == terminal_psi::StructuralAccess::Owned
        && !machine
            .structural_parameter(source.place)
            .is_some_and(|parameter| parameter.access != terminal_psi::StructuralAccess::Owned)
        && !machine.blocks.iter().any(|candidate_block| {
            candidate_block
                .structural_parameters
                .iter()
                .any(|parameter| {
                    parameter.place == source.place
                        && parameter.access != terminal_psi::StructuralAccess::Owned
                })
        })
        && machine
            .structural_place_type(source.place)
            .and_then(|root| crate::static_projection_tip(analyses.types(), root, &source.path))
            .is_some_and(|selected| selected.id == result.structural_type)
        && (module.execution.packages.schemas.is_empty()
            || analyses.package_sites().is_ok_and(|sites| {
                sites
                    .projected_structural_type(machine.id, operation.id)
                    .is_none()
            }))
}

pub fn transfer_needs_payload_history(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> bool {
    transfer_source_target(analyses, machine, operation).is_some()
}

fn transfer_source_target<'op>(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &'op Operation,
) -> Option<(PlaceId, &'op [terminal_psi::StructuralPathSegment], bool)> {
    let result = operation.result.structural()?;
    match &operation.kind {
        OperationKind::MoveStructuralValue { source } => {
            let empty_qualifications =
                result.qualifications.is_empty() && result.projected_qualifications.is_empty();
            let same_owned_static_carrier = is_same_owned_static_move(analyses, machine, operation);
            let all_unrouted_well_formed = empty_qualifications || {
                let domain_index = analyses.domain_index();
                result
                    .qualifications
                    .iter()
                    .chain(
                        result
                            .projected_qualifications
                            .iter()
                            .map(|row| &row.domain),
                    )
                    .all(|&domain| domain_index.is_unrouted_well_formed(domain))
            };
            if same_owned_static_carrier && all_unrouted_well_formed {
                None
            } else {
                Some((source.place, source.path.as_slice(), false))
            }
        }
        // A copy without domains carries nothing the source must still hold.
        OperationKind::StructuralLeafCopy { source, path }
            if !result.qualifications.is_empty() || !result.projected_qualifications.is_empty() =>
        {
            Some((*source, path.as_slice(), true))
        }
        _ => None,
    }
}

/// Refuses a move or leaf copy whose result claims domains its source no
/// longer holds just before the transfer. Other operations pass unchanged.
pub fn validate_transfer_source_memberships(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), &'static str> {
    if transfer_source_target(analyses, machine, operation).is_none() {
        return Ok(());
    }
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
    let rows = analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [machine.id])
        .map_err(|_| "value transfer source has no descriptor closure")?;
    let mut analysis = analyses.analysis(DescriptorSlotKind::BorrowedStorage, &rows);
    validate_transfer_source_memberships_in(
        analyses,
        machine,
        operation,
        position,
        &rows,
        &mut analysis,
        false,
    )
}

pub fn validate_transfer_source_memberships_in(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    position: DescriptorPosition,
    rows: &crate::module_analyses::DescriptorRows<'_>,
    analysis: &mut DescriptorAnalysis<'_>,
    canonical_ids: bool,
) -> Result<(), &'static str> {
    let mut history = PayloadMembershipHistory::new_with_index(
        &analyses.module().types.structural_types,
        &analyses.module().types.structural_domains,
        analyses.types(),
        rows.view(),
        machine,
        canonical_ids,
    );
    validate_transfer_source_memberships_in_history(
        analyses,
        machine,
        operation,
        position,
        analysis,
        &mut history,
    )
}

pub fn validate_transfer_source_memberships_in_history(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    position: DescriptorPosition,
    analysis: &mut DescriptorAnalysis<'_>,
    history: &mut PayloadMembershipHistory<'_>,
) -> Result<(), &'static str> {
    validate_transfer_source_memberships_in_history_deferred(
        analyses, machine, operation, position, analysis, history, None,
    )
}

pub fn validate_transfer_source_memberships_in_history_deferred(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    position: DescriptorPosition,
    analysis: &mut DescriptorAnalysis<'_>,
    history: &mut PayloadMembershipHistory<'_>,
    deferred_tests: Option<&mut Vec<crate::membership_facts::MembershipTest>>,
) -> Result<(), &'static str> {
    let module = analyses.module();
    let Some(result) = operation.result.structural() else {
        return Ok(());
    };
    let Some((source, path, leaf_copy)) = transfer_source_target(analyses, machine, operation)
    else {
        return Ok(());
    };
    let types = &module.types.structural_types;
    let domains = &module.types.structural_domains;
    let mut current = history.selected_payload_before_indexed(
        analyses.types(),
        analysis,
        position,
        source,
        path,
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
        let carries = analyses.package_sites()?.moved_owner_carries_indexed(
            module,
            Some(analyses.types()),
            machine,
            operation,
            current.carrier,
            &live,
        );
        if carries {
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
    let mut missing = Vec::new();
    let domain_index = analyses.domain_index();
    let has_empty_projected = current
        .projected_qualifications
        .iter()
        .any(|row| row.path.is_empty());
    for (add_path, domain) in additions {
        let (_, declaration) = domain_index
            .unique(*domain)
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
        domain_index
            .missing_membership_requirements_indexed(declaration, supplied, &mut missing)
            .ok_or("value transfer has unknown prerequisites")?;
        for row in &missing {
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
        if let Some(deferred) = deferred_tests {
            deferred.extend(tests);
        } else {
            let proved = crate::membership_facts::test_memberships_in(analyses, machine.id, &tests)
                .map_err(|_| "value transfer cannot establish unsupplied routed prerequisites")?;
            if !proved.into_iter().all(|ok| ok) {
                return Err("value transfer cannot establish unsupplied routed prerequisites");
            }
        }
    }
    Ok(())
}
