//! Locate one described function pointer in the native layout of the borrowed record.

use build_providers::plans::EvaluatedFunctionField;
use calling_conventions::FunctionFieldLocation;
use semantic_vocabulary::ScalarType;
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryParameterKind, StructuralFieldType, StructuralTypeShape,
    TerminalModule,
};

pub fn resolve_function_field(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    evaluated: &EvaluatedFunctionField,
) -> Result<FunctionFieldLocation, String> {
    let selector = evaluated.selector();
    let (formal, table) = selected_table(module, boundary, evaluated)?;
    let record = module
        .structural_type(table.structural_type)
        .ok_or("function table formal lost its borrowed type")?;
    if module
        .identities
        .text(record.declaration_identity)
        .map(str::as_bytes)
        != Some(selector.field.owner_identity.as_slice())
    {
        return Err("function field owner differs from the borrowed table".into());
    }
    let StructuralTypeShape::Record { fields, .. } = &record.shape else {
        return Err("function table formal does not borrow a record".into());
    };
    let mut fields = fields.iter().filter(|field| {
        module
            .identities
            .text(field.declaration_identity)
            .is_some_and(|identity| identity.as_bytes() == selector.field.member_identity)
    });
    let field = fields
        .next()
        .ok_or("function field has no declared member in the borrowed table")?;
    if fields.next().is_some()
        || !matches!(field.field_type, StructuralFieldType::Scalar(ScalarType::Integer(integer)) if integer.is_address())
        || field.relevance.is_erased()
    {
        return Err("function field must be one live non-atomic address".into());
    }
    let target = evaluated.target();
    let mut geometry = terminal_semantics::ReferenceStorageGeometry::new(
        module.types.structural_types.iter(),
        |extent| {
            Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                extent,
            ))
        },
    )
    .with_target_carriers(Some(runtime_abi::target_carrier_layout(
        target.native_target(),
    )))
    .with_record_storage(layout::TerminalRecordStorage { module, target });
    let placement = geometry
        .record_fields(record.id)
        .map_err(|error| format!("function table has no closed native layout: {error}"))?
        .into_iter()
        .find(|placement| placement.declaration.id == field.id)
        .ok_or("function field has no native address storage")?;
    if placement.repeated.is_some()
        || placement
            .storage
            .and_then(|storage| storage.stored_scalar())
            .is_some_and(|stored| Some(stored) != field.field_type.scalar_type())
    {
        return Err("function field has no single native address representation".into());
    }
    let byte_offset = placement
        .byte_offset
        .and_then(|offset| u32::try_from(offset).ok())
        .ok_or("function field has no single native address offset")?;
    Ok(FunctionFieldLocation {
        selector: evaluated.receipt().locator_identity_digest(),
        formal,
        byte_offset,
    })
}

fn selected_table<'module>(
    module: &TerminalModule,
    boundary: &'module BoundaryMachineDeclaration,
    evaluated: &EvaluatedFunctionField,
) -> Result<(u32, &'module terminal_psi::StructuralParameterDeclaration), String> {
    let selector = evaluated.selector();
    if module.identities.text(boundary.identity).map(str::as_bytes)
        != Some(selector.table.requirement_application.as_slice())
    {
        return Err("function table formal belongs to a different requirement application".into());
    }
    let formal = u32::try_from(selector.table.declaration_position)
        .map_err(|_| "function table formal exceeds its native coordinate")?;
    // A selector names a source formal. Terminal Psi indexes scalar and
    // structural arguments separately and retains their interleaving here.
    let (prior, rest) = boundary
        .parameter_order
        .split_at_checked(formal as usize)
        .ok_or("function table formal is outside the boundary signature")?;
    if rest.first() != Some(&BoundaryParameterKind::Structural) {
        return Err("function table formal must be structural".into());
    }
    let lane = prior
        .iter()
        .filter(|&&kind| kind == BoundaryParameterKind::Structural)
        .count();
    let table = boundary
        .structural_parameters
        .get(lane)
        .filter(|parameter| {
            parameter.position as usize == lane
                && matches!(
                    parameter.access,
                    terminal_psi::reading_borrow_pair_pattern!()
                )
        })
        .ok_or("function table formal must be a readable record borrow")?;
    Ok((formal, table))
}

/// Trace the table's protection to an external supplier in this Product. An
/// arbitrary source record can contain exactly the same `address` bits.
/// A checked helper may preserve an issued domain while forwarding its table.
pub(super) fn check_table_issuers(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    evaluated: &EvaluatedFunctionField,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
) -> Result<(), String> {
    let (_, table) = selected_table(module, boundary, evaluated)?;
    let required = table
        .additional_input_qualifications
        .iter()
        .filter(|q| q.path.is_empty())
        .map(|q| q.domain);
    for id in table.qualifications.iter().copied().chain(required) {
        let Some(domain) = module.structural_domain(id) else {
            continue;
        };
        if domain.carrier != table.structural_type {
            continue;
        }
        let Some(routes) = &domain.establishment_routes else {
            continue;
        };
        if routes.is_empty() {
            // An unrun access policy leaves an empty issuer placeholder. Only a
            // checked, explicitly empty issuance plan prevents every Omega body
            // from forging the domain, leaving external entry, handoff, or
            // foreign-export arrival as its sole supplier.
            let explicitly_closed = domain
                .access_policy
                .as_ref()
                .is_some_and(|plan| plan.issuance.as_ref().is_some_and(Vec::is_empty));
            if explicitly_closed
                && admits_external_entry_table_supplier(module, retained, profile, id)
            {
                return Ok(());
            }
            continue;
        }
        let all_external = routes
            .iter()
            .all(|route| admits_table_issuer(module, retained, profile, id, route));
        if all_external {
            return Ok(());
        }
    }
    Err("native function table needs provenance from an admitted foreign issuer; a readable record alone cannot establish its function address".into())
}

fn admits_table_issuer(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    domain: semantic_vocabulary::StructuralDomainId,
    route: &terminal_psi::StructuralEstablishmentRoute,
) -> bool {
    let terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
        declaration,
        requirement_identity,
    } = route
    else {
        return false;
    };
    let admitted_binding = retained.rows.iter().any(|row| {
        if !matches!(
            row.binding,
            build_providers::plans::EvaluatedNativeBinding::Import(_)
                | build_providers::plans::EvaluatedNativeBinding::Syscall(_)
        ) {
            return false;
        }
        let Some(issuer) = module.boundary_machine(row.boundary) else {
            return false;
        };
        if issuer.identity != *requirement_identity
            || issuer
                .declaration
                .as_ref()
                .is_none_or(|contract| contract.source.state != *declaration)
        {
            return false;
        }
        let returns_table = matches!(
            &issuer.result,
            terminal_psi::BoundaryMachineResult::Structural(output)
                if output.qualifications.contains(&domain)
                    || output
                        .projected_qualifications
                        .iter()
                        .any(|q| q.domain == domain)
        );
        (returns_table
            || issuer
                .normal_qualifications
                .iter()
                .any(|q| q.domain == domain))
            && super::CheckedNativeBinding::admit_requirement(
                row,
                &retained.identities,
                module,
                profile,
            )
            .is_ok()
    });
    if admitted_binding {
        return true;
    }
    admits_handoff_entry_route(
        module,
        retained,
        profile,
        domain,
        declaration,
        *requirement_identity,
    )
}

/// A bodyless handoff or physical-entry boundary requirement (such as
/// `ProgramStorageEntry::enter`) may appear in `Issuance::Only` only when no
/// checked Omega machine implements it and an admitted entry/export contract
/// for this target actually supplies the domain on arrival.
fn admits_handoff_entry_route(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    domain: semantic_vocabulary::StructuralDomainId,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
) -> bool {
    if route_authorizes_any_checked_body(module, declaration, requirement_identity) {
        return false;
    }
    let handoff_boundary_supplies_domain =
        module.interfaces.boundary_machines.iter().any(|boundary| {
            boundary.identity == requirement_identity
                && boundary
                    .declaration
                    .as_ref()
                    .is_some_and(|contract| contract.source.state == *declaration)
                && boundary
                    .structural_parameters
                    .iter()
                    .any(|parameter| parameter_supplies_domain(parameter, domain))
        });
    handoff_boundary_supplies_domain
        && admits_external_entry_table_supplier(module, retained, profile, domain)
}

/// Mirror `domain_issuance::issuer_route_authorizes` for `BoundaryRequirement`:
/// if any checked Omega body implements this requirement, that body could mint
/// a lookalike table with `as +Domain` or mutate its fields.
fn route_authorizes_any_checked_body(
    module: &TerminalModule,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
) -> bool {
    let in_candidates = module
        .interfaces
        .provider_candidates
        .iter()
        .any(|candidate| {
            candidate.source_requirement_identity == requirement_identity
                || module
                    .boundary_machine(candidate.boundary)
                    .and_then(|boundary| boundary.declaration.as_ref())
                    .is_some_and(|boundary_decl| {
                        let same_direct = boundary_decl.source.state == *declaration
                            && (candidate.source_requirement_identity == requirement_identity
                                || boundary_decl.source.callable == requirement_identity);
                        let same_specialized = boundary_decl
                            .source
                            .specialization
                            .as_ref()
                            .is_some_and(|spec| spec.template_callable == requirement_identity);
                        same_direct || same_specialized
                    })
        });
    if in_candidates {
        return true;
    }
    module
        .proofs
        .closed_conformance_applications
        .iter()
        .any(|application| {
            application.rows.iter().any(|row| {
                row.public_requirement_identity == requirement_identity
                    && row.requirement_declaration == *declaration
                    && row.realization_callable_identity.is_some()
            })
        })
}

fn parameter_supplies_domain(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    domain: semantic_vocabulary::StructuralDomainId,
) -> bool {
    let readable = matches!(
        parameter.access,
        terminal_psi::StructuralAccess::Owned | terminal_psi::reading_borrow_pair_pattern!()
    );
    readable
        && (parameter.qualifications.contains(&domain)
            || parameter
                .projected_qualifications
                .iter()
                .any(|q| q.domain == domain)
            || parameter
                .additional_input_qualifications
                .iter()
                .any(|q| q.domain == domain))
}

fn machine_supplies_domain(
    machine: &terminal_psi::TerminalMachine,
    domain: semantic_vocabulary::StructuralDomainId,
) -> bool {
    machine.declaration.is_some()
        && machine
            .structural_parameters
            .iter()
            .any(|parameter| parameter_supplies_domain(parameter, domain))
}

fn boundary_supplies_domain(
    boundary: &BoundaryMachineDeclaration,
    domain: semantic_vocabulary::StructuralDomainId,
) -> bool {
    boundary
        .structural_parameters
        .iter()
        .any(|parameter| parameter_supplies_domain(parameter, domain))
}

/// Verify that an admitted physical entry, handoff adapter, component provider
/// export, or foreign shared-library export receives `domain` on an inbound
/// readable parameter for `profile`.
fn admits_external_entry_table_supplier(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    domain: semantic_vocabulary::StructuralDomainId,
) -> bool {
    // 1. Target physical entry contract recorded directly in `TerminalModule`
    // (survives saved Psi with no extra metadata).
    if let Ok(contract) = module.program_entry_contract(profile.target_name())
        && module
            .machine(contract.entry)
            .is_some_and(|machine| machine_supplies_domain(machine, domain))
    {
        return true;
    }
    // 2. Independently compiled component provider exports recorded directly in
    // `TerminalModule` (survives saved Psi).
    let supplied_by_provider_export = module.interfaces.provider_exports.iter().any(|export| {
        export.check_members(module).is_ok()
            && export.members.iter().any(|member| {
                module
                    .boundary_machine(member.boundary)
                    .is_some_and(|boundary| boundary_supplies_domain(boundary, domain))
                    && module
                        .machine(member.machine)
                        .is_some_and(|machine| machine_supplies_domain(machine, domain))
            })
    });
    if supplied_by_provider_export {
        return true;
    }
    // 3. Admitted physical entry adapters (for example `UefiPhysicalEntry`) and
    // Build-exported foreign shared-library entries (`Build::export_native`),
    // committed into `RetainedNativeBindings` during proposal projection.
    retained
        .entry_table_suppliers
        .iter()
        .any(|supplier| match *supplier {
            super::EntryTableSupplier::PhysicalEntry { machine, boundary } => {
                let Some(entry_machine) = module.machine(machine) else {
                    return false;
                };
                if !machine_supplies_domain(entry_machine, domain) {
                    return false;
                }
                match boundary {
                    Some(boundary_id) => {
                        module.program_entry_contract(profile.target_name()).is_ok()
                            && module
                                .boundary_machine(boundary_id)
                                .is_some_and(|decl| boundary_supplies_domain(decl, domain))
                            && module
                                .interfaces
                                .provider_candidates
                                .iter()
                                .any(|candidate| {
                                    candidate.boundary == boundary_id
                                        && candidate.candidate == machine
                                })
                    }
                    None => module
                        .program_entry_contract(profile.target_name())
                        .is_ok_and(|contract| contract.entry == machine),
                }
            }
            super::EntryTableSupplier::ForeignExport { machine } => module
                .machine(machine)
                .is_some_and(|entry_machine| machine_supplies_domain(entry_machine, domain)),
        })
}

/// The calling plan owns whether the declared table formal is passed to the native callee.
pub struct FunctionFieldDispatch {
    pub byte_offset: u32,
    pub table_operand: u32,
    pub dispatch_only: bool,
}

pub fn function_field_dispatch(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    evaluated: &EvaluatedFunctionField,
    application: &calling_conventions::BoundaryCallingApplication,
) -> Result<FunctionFieldDispatch, String> {
    let FunctionFieldLocation {
        formal,
        byte_offset,
        ..
    } = resolve_function_field(module, boundary, evaluated)?;
    if application
        .dispatch_only_formal
        .is_some_and(|selected| selected != formal)
    {
        return Err("calling plan omits a different table formal".into());
    }
    Ok(FunctionFieldDispatch {
        byte_offset,
        table_operand: application.call_projection()?.operand_for_formal(formal)?,
        dispatch_only: application.dispatch_only_formal == Some(formal),
    })
}
