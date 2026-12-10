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
    let StructuralTypeShape::Record { fields, storage } = &record.shape else {
        return Err("function table formal does not borrow a record".into());
    };
    if matches!(
        storage,
        terminal_psi::StructuralRecordStorage::AccessView(_)
    ) {
        return resolve_access_view_function_field(module, evaluated, formal, record.id);
    }
    if module
        .identities
        .text(record.declaration_identity)
        .map(str::as_bytes)
        != Some(selector.field.owner_identity.as_slice())
    {
        return Err("function field owner differs from the borrowed table".into());
    }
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
    .with_record_storage(crate::layout::TerminalRecordStorage { module, target });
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

/// Resolve a function-pointer field through a placed `AccessView` carrier
/// (`|access|::view_extent`), verifying that the semantic schema owns the exact
/// live non-atomic `address` field, that the access policy permits reading it,
/// and that its physical offset and pointer width match the target layout.
fn resolve_access_view_function_field(
    module: &TerminalModule,
    evaluated: &EvaluatedFunctionField,
    formal: u32,
    carrier: semantic_vocabulary::StructuralTypeId,
) -> Result<FunctionFieldLocation, String> {
    let selector = evaluated.selector();
    let mut matching_views = module
        .access
        .access_view_plans
        .iter()
        .filter(|plan| plan.carrier == carrier);
    let view_plan = match (matching_views.next(), matching_views.next()) {
        (Some(plan), None) => plan,
        (None, _) => {
            return Err("function table access view lost its validated access plan".into());
        }
        (Some(_), Some(_)) => {
            return Err("function table access view matched multiple access plans".into());
        }
    };
    let schema = module
        .structural_type(view_plan.schema)
        .ok_or("function table access view lost its semantic schema")?;
    if module
        .identities
        .text(schema.declaration_identity)
        .map(str::as_bytes)
        != Some(selector.field.owner_identity.as_slice())
    {
        return Err("function field owner differs from the borrowed table".into());
    }
    let StructuralTypeShape::Record { fields, .. } = &schema.shape else {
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
    let mut matching_view_fields = view_plan
        .fields
        .iter()
        .filter(|view_field| view_field.schema_field == field.identity);
    let view_field = match (matching_view_fields.next(), matching_view_fields.next()) {
        (Some(view_field), None) => view_field,
        (None, _) => {
            return Err("function field is not readable through the borrowed access view".into());
        }
        (Some(_), Some(_)) => {
            return Err("function field matched multiple slots in the borrowed access view".into());
        }
    };
    if !view_field
        .operations
        .iter()
        .any(|op| op.kind == terminal_psi::TerminalAccessorKind::Read)
    {
        return Err("function field is not readable through the borrowed access view".into());
    }
    let access_entry = view_plan
        .placement
        .access()
        .plan()
        .entries()
        .get(view_field.access_slot as usize)
        .ok_or("function field lost its validated access slot")?;
    if !access_entry.access().operation_names().contains(&"read") {
        return Err("function field is not readable through the borrowed access view".into());
    }
    let descriptor = view_plan
        .placement
        .access()
        .field_descriptor(access_entry.key());
    let region = view_plan
        .placement
        .access()
        .field_region(access_entry.key());
    let offset = descriptor
        .map(|d| d.container_byte_offset())
        .or_else(|| region.map(|r| r.byte_offset()))
        .ok_or("function field has no single native address offset")?;
    let byte_length = region
        .map(|r| r.byte_length())
        .or_else(|| descriptor.map(|d| d.effect_footprint().length_bytes()))
        .ok_or("function field has no single native address representation")?;
    let pointer_bytes =
        runtime_abi::target_carrier_layout(evaluated.target().native_target()).pointer_byte_size;
    if byte_length != pointer_bytes {
        return Err("function field has no single native address representation".into());
    }
    let byte_offset =
        u32::try_from(offset).map_err(|_| "function field has no single native address offset")?;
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
/// A checked helper may preserve an issued domain while forwarding its table,
/// and `|access|::view_extent` may project a checked `@T` view from an
/// `Extent in Granted` whose own provenance traces back to an admitted
/// external, entry, or firmware table supplier.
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
    let mut visited = Vec::new();
    for id in table.qualifications.iter().copied().chain(required) {
        visited.clear();
        if admits_table_domain(
            module,
            retained,
            profile,
            table.structural_type,
            id,
            &mut visited,
        ) {
            return Ok(());
        }
    }
    if admits_access_view_table(module, retained, profile, table.structural_type) {
        return Ok(());
    }
    Err("native function table needs provenance from an admitted foreign issuer; a readable record alone cannot establish its function address".into())
}

/// Evaluate the exact sealed establishment routes governing `domain`, whether
/// recorded directly in `establishment_routes` or in a checked `access_policy`
/// (`Issuance::Only { routes }`), without allocating a temporary `Vec`.
/// Returns `false` when issuance is unrestricted or unevaluated.
fn check_domain_routes(
    domain: &terminal_psi::StructuralDomainDeclaration,
    mut on_empty: impl FnMut() -> bool,
    mut on_route: impl FnMut(&terminal_psi::StructuralEstablishmentRoute) -> bool,
) -> bool {
    let Some(direct) = domain.establishment_routes.as_ref() else {
        return false;
    };
    if !direct.is_empty() {
        return direct.iter().all(&mut on_route);
    }
    let Some(plan_routes) = domain
        .access_policy
        .as_ref()
        .and_then(|plan| plan.issuance.as_ref())
    else {
        return false;
    };
    if plan_routes.is_empty() {
        on_empty()
    } else {
        plan_routes.iter().all(|(_, route)| on_route(route))
    }
}

fn admits_table_domain(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    carrier: semantic_vocabulary::StructuralTypeId,
    id: semantic_vocabulary::StructuralDomainId,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
) -> bool {
    if visited.contains(&id) {
        return false;
    }
    let Some(domain) = module.structural_domain(id) else {
        return false;
    };
    if domain.carrier != carrier {
        return false;
    }
    visited.push(id);
    let admitted = check_domain_routes(
        domain,
        || admits_external_entry_table_supplier(module, retained, profile, id),
        |route| admits_table_issuer(module, retained, profile, carrier, id, route, visited),
    );
    visited.pop();
    admitted
}

fn admits_table_issuer(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    carrier: semantic_vocabulary::StructuralTypeId,
    domain: semantic_vocabulary::StructuralDomainId,
    route: &terminal_psi::StructuralEstablishmentRoute,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
) -> bool {
    match route {
        terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
            declaration,
            requirement_identity,
        } => {
            if admits_native_binding_route(
                module,
                retained,
                profile,
                domain,
                declaration,
                *requirement_identity,
            ) {
                return true;
            }
            if admits_handoff_entry_route(
                module,
                retained,
                profile,
                domain,
                declaration,
                *requirement_identity,
            ) {
                return true;
            }
            admits_view_extent_route(
                module,
                retained,
                profile,
                carrier,
                declaration,
                *requirement_identity,
                visited,
            )
        }
        terminal_psi::StructuralEstablishmentRoute::ExactMachine {
            declaration,
            machine_identity,
        } => admits_view_extent_wrapper_machine(
            module,
            retained,
            profile,
            carrier,
            declaration,
            *machine_identity,
            visited,
        ),
        terminal_psi::StructuralEstablishmentRoute::CheckedRequirement { .. } => false,
    }
}

fn machine_matches_route(
    module: &TerminalModule,
    contract: &terminal_psi::CheckedMachineDeclaration,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    machine_identity: terminal_psi::TerminalIdentityIndex,
) -> bool {
    let direct = module
        .identities
        .text(machine_identity)
        .zip(module.identities.text(contract.callable))
        .is_some_and(|(issued, callable)| {
            issued
                == terminal_psi::CheckedMachineDeclaration::callable_evidence_identity(
                    callable,
                    contract
                        .specialization
                        .as_ref()
                        .map(|application| &application.commitment),
                )
        })
        && contract.semantic_declaration == declaration.identity();
    let specialized = contract.specialization.as_ref().is_some_and(|spec| {
        spec.template_semantic_declaration == declaration.identity()
            && spec.template_callable == machine_identity
            && module
                .identities
                .text(spec.template_callable)
                .is_some_and(|identity| !identity.is_empty())
    });
    direct || specialized
}

fn boundary_matches_route(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
) -> bool {
    boundary.declaration.as_ref().is_some_and(|contract| {
        let direct_id = boundary.identity == requirement_identity
            || contract.source.callable == requirement_identity
            || module
                .identities
                .text(requirement_identity)
                .zip(module.identities.text(contract.source.callable))
                .is_some_and(|(issued, callable)| {
                    issued
                        == terminal_psi::CheckedMachineDeclaration::callable_evidence_identity(
                            callable,
                            contract
                                .source
                                .specialization
                                .as_ref()
                                .map(|application| &application.commitment),
                        )
                });
        let direct = direct_id && contract.source.state == *declaration;
        let specialized = contract.source.specialization.as_ref().is_some_and(|spec| {
            spec.template_callable == requirement_identity
                && (contract.source.state == *declaration
                    || spec.template_semantic_declaration == declaration.identity())
        });
        direct || specialized
    })
}

fn structural_type_contains(
    module: &TerminalModule,
    root: semantic_vocabulary::StructuralTypeId,
    target: semantic_vocabulary::StructuralTypeId,
    seen: &mut Vec<semantic_vocabulary::StructuralTypeId>,
) -> bool {
    if root == target {
        return true;
    }
    if seen.contains(&root) {
        return false;
    }
    let Some(decl) = module.structural_type(root) else {
        return false;
    };
    seen.push(root);
    let found = match &decl.shape {
        StructuralTypeShape::Reference { referent, .. } => {
            structural_type_contains(module, *referent, target, seen)
        }
        StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. } => {
            structural_type_contains(module, *element, target, seen)
        }
        StructuralTypeShape::Record { fields, .. } => fields.iter().any(|field| {
            field
                .field_type
                .as_structural()
                .is_some_and(|child| structural_type_contains(module, child, target, seen))
        }),
        StructuralTypeShape::Sum { cases } => cases.iter().any(|case| {
            case.fields.iter().any(|field| {
                field
                    .field_type
                    .as_structural()
                    .is_some_and(|child| structural_type_contains(module, child, target, seen))
            })
        }),
        StructuralTypeShape::Mixed { fields, cases } => {
            fields.iter().any(|field| {
                field
                    .field_type
                    .as_structural()
                    .is_some_and(|child| structural_type_contains(module, child, target, seen))
            }) || cases.iter().any(|case| {
                case.fields.iter().any(|field| {
                    field
                        .field_type
                        .as_structural()
                        .is_some_and(|child| structural_type_contains(module, child, target, seen))
                })
            })
        }
        _ => false,
    };
    seen.pop();
    found
}

fn is_access_view_carrier(
    module: &TerminalModule,
    carrier: semantic_vocabulary::StructuralTypeId,
) -> bool {
    module.structural_type(carrier).is_some_and(|record| {
        matches!(
            record.shape,
            StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::AccessView(_),
                ..
            }
        )
    })
}

fn has_local_access_view_establishment(
    module: &TerminalModule,
    carrier: semantic_vocabulary::StructuralTypeId,
) -> bool {
    module.machines.iter().any(|machine| {
        machine.blocks.iter().any(|block| {
            block.operations.iter().any(|op| {
                matches!(
                    op.kind,
                    terminal_psi::OperationKind::EstablishAccessReference { .. }
                ) && op.result.structural().is_some_and(|result| {
                    module
                        .structural_type(result.structural_type)
                        .is_some_and(|ty| {
                            matches!(
                                ty.shape,
                                StructuralTypeShape::Reference { referent, .. }
                                    if referent == carrier
                            )
                        })
                })
            })
        })
    })
}

/// Admit an `ExactMachine` issuer for a sealed domain on an `AccessView` table
/// carrier when:
/// 1. `carrier` is an `AccessView` with no local `EstablishAccessReference` in
///    the module, and every lifecycle plan producing `carrier` on `profile` is
///    a compiler-primitive `View` over `TerminalAccessOwner::Extent`.
/// 2. Every specialization of the issuer machine takes no parameter containing
///    `carrier` or its raw schema record (preventing laundering an unsealed
///    view), requires at least one readable `Extent` carrying `Granted` plus an
///    admitted `Extent` provenance domain, and requires an admitted `Extent`
///    domain on every `Extent`-bearing parameter it accepts.
/// 3. Walking the issuer's transitive machine call closure finds at least one
///    validated compiler-primitive `View` boundary call for `carrier` and no
///    indirect calls, raw `BorrowAt`, or operations/boundaries that construct
///    or introduce a fresh `Extent`.
fn admits_view_extent_wrapper_machine(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    carrier: semantic_vocabulary::StructuralTypeId,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    machine_identity: terminal_psi::TerminalIdentityIndex,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
) -> bool {
    if !is_access_view_carrier(module, carrier)
        || has_local_access_view_establishment(module, carrier)
    {
        return false;
    }
    let view_schema = module
        .access
        .access_view_plans
        .iter()
        .find(|plan| plan.carrier == carrier)
        .map(|plan| plan.schema);
    let matching_plans: Vec<_> = module
        .access
        .access_lifecycle_plans
        .iter()
        .filter(|plan| {
            plan.target
                .as_ref()
                .is_none_or(|target| target.target == profile.target_name())
                && view_lifecycle_produces_carrier(module, plan, carrier)
        })
        .collect();
    if matching_plans.is_empty() {
        return false;
    }
    let mut extent_carrier_and_granted = None;
    let mut allowed_view_boundaries = Vec::with_capacity(matching_plans.len());
    for plan in &matching_plans {
        if plan.operation != terminal_psi::TerminalAccessLifecycleOperation::View
            || !matches!(
                plan.execution,
                terminal_psi::TerminalAccessLifecycleExecution::CompilerPrimitive { .. }
            )
            || plan.storage.owner != terminal_psi::TerminalAccessOwner::Extent
        {
            return false;
        }
        let pair = (plan.storage.carrier, plan.storage.granted);
        if let Some(existing) = extent_carrier_and_granted {
            if existing != pair {
                return false;
            }
        } else {
            extent_carrier_and_granted = Some(pair);
        }
        allowed_view_boundaries.push(plan.boundary);
    }
    let Some((extent_carrier, granted)) = extent_carrier_and_granted else {
        return false;
    };

    let issuers: Vec<_> = module
        .machines
        .iter()
        .filter(|machine| {
            machine.declaration.as_ref().is_some_and(|contract| {
                machine_matches_route(module, contract, declaration, machine_identity)
            })
        })
        .collect();
    if issuers.is_empty() {
        return false;
    }
    issuers.into_iter().all(|issuer| {
        let mut seen = Vec::new();
        // Prevent laundering an existing unsealed AccessView or schema record.
        for parameter in &issuer.structural_parameters {
            seen.clear();
            if structural_type_contains(module, parameter.structural_type, carrier, &mut seen) {
                return false;
            }
            seen.clear();
            if let Some(schema) = view_schema
                && structural_type_contains(module, parameter.structural_type, schema, &mut seen)
            {
                return false;
            }
        }
        // Every Extent-bearing parameter must carry Granted + an admitted Extent domain,
        // and at least one direct readable Extent parameter must be present.
        let mut saw_admitted_extent = false;
        for parameter in &issuer.structural_parameters {
            seen.clear();
            if !structural_type_contains(
                module,
                parameter.structural_type,
                extent_carrier,
                &mut seen,
            ) {
                continue;
            }
            if parameter.structural_type != extent_carrier
                || !matches!(
                    parameter.access,
                    terminal_psi::StructuralAccess::Owned
                        | terminal_psi::reading_borrow_pair_pattern!()
                )
            {
                return false;
            }
            let has_granted = parameter.qualifications.contains(&granted)
                || parameter
                    .additional_input_qualifications
                    .iter()
                    .any(|q| q.path.is_empty() && q.domain == granted);
            if !has_granted {
                return false;
            }
            let has_admitted_extent = parameter
                .qualifications
                .iter()
                .copied()
                .chain(
                    parameter
                        .additional_input_qualifications
                        .iter()
                        .filter(|q| q.path.is_empty())
                        .map(|q| q.domain),
                )
                .any(|extent_domain| {
                    admits_extent_domain(
                        module,
                        retained,
                        profile,
                        extent_carrier,
                        extent_domain,
                        visited,
                    )
                });
            if !has_admitted_extent {
                return false;
            }
            saw_admitted_extent = true;
        }
        if !saw_admitted_extent {
            return false;
        }
        wrapper_closure_only_views_input_extent(
            module,
            issuer.id,
            carrier,
            extent_carrier,
            &allowed_view_boundaries,
        )
    })
}

fn wrapper_closure_only_views_input_extent(
    module: &TerminalModule,
    root_machine: semantic_vocabulary::MachineId,
    carrier: semantic_vocabulary::StructuralTypeId,
    extent_carrier: semantic_vocabulary::StructuralTypeId,
    allowed_view_boundaries: &[semantic_vocabulary::BoundaryMachineId],
) -> bool {
    let mut stack = vec![root_machine];
    let mut visited = Vec::new();
    let mut seen = Vec::new();
    let mut invoked_view_boundary = false;

    while let Some(machine_id) = stack.pop() {
        if visited.contains(&machine_id) {
            continue;
        }
        visited.push(machine_id);
        let Some(machine) = module.machine(machine_id) else {
            return false;
        };
        for block in &machine.blocks {
            for op in &block.operations {
                match &op.kind {
                    terminal_psi::OperationKind::CallMachine { .. }
                    | terminal_psi::OperationKind::BorrowAt { .. } => {
                        return false;
                    }
                    terminal_psi::OperationKind::Call { callee, .. }
                    | terminal_psi::OperationKind::CallUnit { callee, .. }
                    | terminal_psi::OperationKind::CallStructuralScalar { callee, .. }
                    | terminal_psi::OperationKind::CallStructural { callee, .. }
                    | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                        callee,
                        ..
                    } => {
                        stack.push(*callee);
                    }
                    terminal_psi::OperationKind::BoundaryCall { boundary, .. } => {
                        let Some(decl) = module.boundary_machine(*boundary) else {
                            return false;
                        };
                        if let terminal_psi::BoundaryMachineResult::Structural(result) =
                            &decl.result
                        {
                            seen.clear();
                            if structural_type_contains(
                                module,
                                result.structural_type,
                                extent_carrier,
                                &mut seen,
                            ) {
                                return false;
                            }
                            seen.clear();
                            if structural_type_contains(
                                module,
                                result.structural_type,
                                carrier,
                                &mut seen,
                            ) {
                                if allowed_view_boundaries.contains(boundary) {
                                    invoked_view_boundary = true;
                                } else {
                                    return false;
                                }
                            }
                        } else if allowed_view_boundaries.contains(boundary) {
                            invoked_view_boundary = true;
                        }
                    }
                    terminal_psi::OperationKind::EstablishRecord { .. }
                    | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                    | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                    | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                    | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                    | terminal_psi::OperationKind::EstablishStructuralArray { .. } => {
                        if let Some(result) = op.result.structural() {
                            seen.clear();
                            if structural_type_contains(
                                module,
                                result.structural_type,
                                extent_carrier,
                                &mut seen,
                            ) {
                                return false;
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let terminal_psi::Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
                stack.push(*callee);
            }
        }
    }
    invoked_view_boundary
}

fn admits_native_binding_route(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    domain: semantic_vocabulary::StructuralDomainId,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
) -> bool {
    retained.rows.iter().any(|row| {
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
        if issuer.identity != requirement_identity
            || issuer
                .declaration
                .as_ref()
                .is_none_or(|contract| contract.source.state != *declaration)
        {
            return false;
        }
        boundary_returns_or_qualifies_domain(issuer, domain)
            && super::CheckedNativeBinding::admit_requirement(
                row,
                &retained.identities,
                module,
                profile,
            )
            .is_ok()
    })
}

fn boundary_returns_or_qualifies_domain(
    issuer: &BoundaryMachineDeclaration,
    domain: semantic_vocabulary::StructuralDomainId,
) -> bool {
    let returns_domain = matches!(
        &issuer.result,
        terminal_psi::BoundaryMachineResult::Structural(output)
            if output.qualifications.contains(&domain)
                || output
                    .projected_qualifications
                    .iter()
                    .any(|q| q.domain == domain)
    );
    let ensures_domain = issuer.membership_ensures.iter().any(|membership| {
        matches!(
            membership,
            terminal_psi::RuntimeDomainMembership::Structural {
                domain: ensured,
                ..
            } if *ensured == domain
        )
    });
    returns_domain
        || ensures_domain
        || issuer
            .normal_qualifications
            .iter()
            .any(|q| q.domain == domain)
}

/// An `AccessView` record cannot be constructed by ordinary source literals.
/// Admit it as a function table only when every `TerminalAccessLifecyclePlan`
/// targeting this profile that produces it is a compiler-primitive `View` over
/// an admitted `Extent in Granted`, and no machine establishes a local
/// `AccessReference` to it.
fn admits_access_view_table(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    carrier: semantic_vocabulary::StructuralTypeId,
) -> bool {
    if !is_access_view_carrier(module, carrier)
        || has_local_access_view_establishment(module, carrier)
    {
        return false;
    }
    let mut matching_plans = module
        .access
        .access_lifecycle_plans
        .iter()
        .filter(|plan| {
            plan.target
                .as_ref()
                .is_none_or(|target| target.target == profile.target_name())
                && view_lifecycle_produces_carrier(module, plan, carrier)
        })
        .peekable();
    if matching_plans.peek().is_none() {
        return false;
    }
    let mut visited = Vec::new();
    matching_plans.all(|plan| {
        let Some(issuer) = module.boundary_machine(plan.boundary) else {
            return false;
        };
        visited.clear();
        admits_view_extent_plan(module, retained, profile, issuer, plan, &mut visited)
    })
}

fn view_lifecycle_produces_carrier(
    module: &TerminalModule,
    plan: &terminal_psi::TerminalAccessLifecyclePlan,
    carrier: semantic_vocabulary::StructuralTypeId,
) -> bool {
    plan.schema == carrier
        || module.access.access_view_plans.iter().any(|view| {
            view.carrier == carrier && terminal_semantics::access_view_matches_lifecycle(view, plan)
        })
}

/// Admit a `BoundaryRequirement` route when it names a compiler-primitive
/// `|access|::view_extent` (`view_from_profile` / `view_mut_from_profile`)
/// lifecycle over an `Extent in Granted` with admitted provenance.
fn admits_view_extent_route(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    carrier: semantic_vocabulary::StructuralTypeId,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
) -> bool {
    if route_authorizes_any_checked_body(module, declaration, requirement_identity) {
        return false;
    }
    let Some(issuer) = module.interfaces.boundary_machines.iter().find(|boundary| {
        boundary.identity == requirement_identity
            && boundary
                .declaration
                .as_ref()
                .is_some_and(|contract| contract.source.state == *declaration)
    }) else {
        return false;
    };
    module.access.access_lifecycle_plans.iter().any(|plan| {
        plan.boundary == issuer.id
            && plan
                .target
                .as_ref()
                .is_none_or(|target| target.target == profile.target_name())
            && view_lifecycle_produces_carrier(module, plan, carrier)
            && admits_view_extent_plan(module, retained, profile, issuer, plan, visited)
    })
}

fn admits_view_extent_plan(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    issuer: &BoundaryMachineDeclaration,
    plan: &terminal_psi::TerminalAccessLifecyclePlan,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
) -> bool {
    if plan.operation != terminal_psi::TerminalAccessLifecycleOperation::View
        || !matches!(
            plan.execution,
            terminal_psi::TerminalAccessLifecycleExecution::CompilerPrimitive { .. }
        )
        || plan.storage.owner != terminal_psi::TerminalAccessOwner::Extent
    {
        return false;
    }
    let Some(storage) = issuer.structural_parameters.first() else {
        return false;
    };
    if storage.structural_type != plan.storage.carrier
        || !matches!(storage.access, terminal_psi::reading_borrow_pair_pattern!())
    {
        return false;
    }
    let has_granted = storage.qualifications.contains(&plan.storage.granted)
        || storage
            .additional_input_qualifications
            .iter()
            .any(|q| q.path.is_empty() && q.domain == plan.storage.granted);
    if !has_granted {
        return false;
    }
    storage
        .qualifications
        .iter()
        .copied()
        .chain(
            storage
                .additional_input_qualifications
                .iter()
                .filter(|q| q.path.is_empty())
                .map(|q| q.domain),
        )
        .any(|extent_domain| {
            admits_extent_domain(
                module,
                retained,
                profile,
                plan.storage.carrier,
                extent_domain,
                visited,
            )
        })
}

/// Verify that an `Extent` domain (either `Extent::Granted` itself or a
/// narrower sealing domain required alongside `Granted`) can only be issued by
/// an admitted external binding, entry supplier, or firmware table supplier.
fn admits_extent_domain(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    extent_carrier: semantic_vocabulary::StructuralTypeId,
    id: semantic_vocabulary::StructuralDomainId,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
) -> bool {
    if visited.contains(&id) {
        return false;
    }
    let Some(domain) = module.structural_domain(id) else {
        return false;
    };
    if domain.carrier != extent_carrier {
        return false;
    }
    visited.push(id);
    let admitted = check_domain_routes(
        domain,
        || admits_external_entry_table_supplier(module, retained, profile, id),
        |route| admits_extent_issuer(module, retained, profile, id, route, visited),
    );
    visited.pop();
    admitted
}

fn admits_extent_issuer(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    domain: semantic_vocabulary::StructuralDomainId,
    route: &terminal_psi::StructuralEstablishmentRoute,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
) -> bool {
    match route {
        terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
            declaration,
            requirement_identity,
        } => {
            if admits_native_binding_route(
                module,
                retained,
                profile,
                domain,
                declaration,
                *requirement_identity,
            ) || admits_handoff_entry_route(
                module,
                retained,
                profile,
                domain,
                declaration,
                *requirement_identity,
            ) {
                return true;
            }
            // A boundary requirement that projects an extent from an already
            // admitted firmware table (such as a table-owned pointer field).
            module.interfaces.boundary_machines.iter().any(|issuer| {
                boundary_matches_route(module, issuer, declaration, *requirement_identity)
                    && boundary_returns_or_qualifies_domain(issuer, domain)
                    && parameters_require_admitted_table(
                        module,
                        retained,
                        profile,
                        &issuer.structural_parameters,
                        visited,
                    )
            })
        }
        terminal_psi::StructuralEstablishmentRoute::ExactMachine {
            declaration,
            machine_identity,
        } => module.machines.iter().any(|issuer| {
            issuer.declaration.as_ref().is_some_and(|contract| {
                machine_matches_route(module, contract, declaration, *machine_identity)
            }) && parameters_require_admitted_table(
                module,
                retained,
                profile,
                &issuer.structural_parameters,
                visited,
            )
        }),
        terminal_psi::StructuralEstablishmentRoute::CheckedRequirement { .. } => false,
    }
}

fn parameters_require_admitted_table(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    parameters: &[terminal_psi::StructuralParameterDeclaration],
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
) -> bool {
    parameters.iter().any(|parameter| {
        let readable = matches!(
            parameter.access,
            terminal_psi::StructuralAccess::Owned | terminal_psi::reading_borrow_pair_pattern!()
        );
        if !readable {
            return false;
        }
        let required = parameter
            .additional_input_qualifications
            .iter()
            .filter(|q| q.path.is_empty())
            .map(|q| q.domain);
        parameter
            .qualifications
            .iter()
            .copied()
            .chain(required)
            .any(|parent_domain| {
                admits_table_domain(
                    module,
                    retained,
                    profile,
                    parameter.structural_type,
                    parent_domain,
                    visited,
                )
            })
    })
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
