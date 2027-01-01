// Program entry-contract attachment and arrival-witness construction.

use super::*;
use semantic_vocabulary::IntegerType;

pub fn arrival_integer(scalar: PhysicalArrivalScalar, address: IntegerType) -> Option<IntegerType> {
    use semantic_vocabulary::IntegerSign;
    match scalar {
        PhysicalArrivalScalar::Address => Some(address),
        PhysicalArrivalScalar::I32 => IntegerType::new(IntegerSign::Signed, 32).ok(),
        PhysicalArrivalScalar::I64 => IntegerType::new(IntegerSign::Signed, 64).ok(),
        PhysicalArrivalScalar::U32 => IntegerType::new(IntegerSign::Unsigned, 32).ok(),
        PhysicalArrivalScalar::U64 => IntegerType::new(IntegerSign::Unsigned, 64).ok(),
    }
}

/// Attach canonical [`terminal_psi::TerminalProgramEntryContract`], matching
/// [`terminal_psi::TerminalServiceSchema`], [`terminal_psi::CallingAbiDeclaration`],
/// [`terminal_psi::CallingPolicyRequest`], and proof-scope rows to a side-table
/// [`Elaboration`] for each bound target deployment.
pub fn attach_side_table_program_entry_contracts(
    elaboration: &mut Elaboration,
    entries: &[SideTableEntryContractInput<'_>],
    address_type: IntegerType,
) -> Result<(), &'static str> {
    let Some(terminal_psi::TargetMachineCallable::Machine(entry_machine)) =
        elaboration.module.entry
    else {
        return Ok(());
    };
    if entries.is_empty()
        || !elaboration
            .module
            .interfaces
            .program_entry_contracts
            .is_empty()
    {
        return Ok(());
    }

    let first_custody = entries[0].custody;
    let has_any_policy = entries.iter().any(|entry| entry.policy_machine.is_some());
    if has_any_policy {
        populate_side_table_proof_scope(elaboration, first_custody, None);
    }

    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut seen_targets: Vec<&str> = Vec::new();
    for entry in entries {
        if entry.boundary_schema.is_empty() || entry.physical_source_digest == [0; 32] {
            return Err("program entry lost its boundary schema or physical source digest");
        }
        if seen_targets.contains(&entry.target_name) {
            continue;
        }
        // The service surface and calling storage describe the same arrivals.
        // A shared physical/semantic requirement has only one declaration.
        let is_linux_cli =
            entry.entry_schema == semantic_vocabulary::ProgramEntrySchema::LinuxCliApplication;
        let existing_cli_type = is_linux_cli
            .then(|| {
                elaboration
                    .module
                    .types
                    .structural_types
                    .iter()
                    .find_map(|decl| {
                        let terminal_psi::StructuralTypeShape::ElementView {
                            element,
                            access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                        } = decl.shape
                        else {
                            return None;
                        };
                        let elem = terminal_psi::find_structural_type(
                            &elaboration.module.types.structural_types,
                            element,
                        )?;
                        if elem.shape.is_shared_readable_byte_view() {
                            let text = identities.text(decl.identity)?.to_owned();
                            Some((decl.id, text))
                        } else {
                            None
                        }
                    })
            })
            .flatten();
        let cli_arg_type = is_linux_cli.then(|| {
            existing_cli_type
                .as_ref()
                .map(|(_, text)| text.clone())
                .unwrap_or_else(|| "@[@[u8]]".to_owned())
        });
        let target_entry_id = entry.entry_machine.unwrap_or(entry_machine);
        let is_direct_physical =
            entry.physical_arrival_requirement == Some(entry.semantic_arrival_requirement);
        let target_entry_pos = elaboration.module.machine_position(target_entry_id);
        let visible_entry_signature = target_entry_pos.and_then(|position| {
            let machine = &elaboration.module.machines[position];
            if !is_direct_physical
                && (machine.structural_parameters.is_empty() || !machine.parameters.is_empty())
            {
                return None;
            }
            let checked = machine.declaration.as_ref()?;
            if checked.parameter_types.len() != machine.parameter_order.len() {
                return None;
            }
            let param_names: Option<Vec<String>> = checked
                .parameter_types
                .iter()
                .map(|&ty| identities.text(ty).map(str::to_owned))
                .collect();
            let param_names = param_names?;
            let result_name = match machine.result {
                terminal_psi::TerminalMachineResult::Unit => None,
                _ => Some(identities.text(checked.result_type)?.to_owned()),
            };
            let mut scalar_storage = |scalar| {
                ensure_side_table_structural_scalar(
                    &mut elaboration.module.types.structural_types,
                    &mut identities,
                    scalar,
                    &format_scalar_carrier_name(scalar),
                )
            };
            let mut scalars = machine.parameters.iter();
            let mut records = machine.structural_parameters.iter();
            let mut abi_params = Vec::with_capacity(machine.parameter_order.len());
            for kind in &machine.parameter_order {
                abi_params.push(match kind {
                    terminal_psi::BoundaryParameterKind::Scalar => (
                        scalar_storage(scalars.next()?.scalar_type),
                        terminal_psi::StructuralAccess::Owned,
                    ),
                    terminal_psi::BoundaryParameterKind::Structural => {
                        let parameter = records.next()?;
                        (parameter.structural_type, parameter.access)
                    }
                });
            }
            if scalars.next().is_some() || records.next().is_some() {
                return None;
            }
            let abi_result = match &machine.result {
                terminal_psi::TerminalMachineResult::Structural(value) => {
                    Some(value.structural_type)
                }
                terminal_psi::TerminalMachineResult::Scalar(value) => {
                    Some(scalar_storage(value.scalar_type))
                }
                terminal_psi::TerminalMachineResult::Unit => None,
            };
            Some((param_names, result_name, abi_params, abi_result))
        });
        let (semantic_param_names, semantic_result_name, semantic_abi_override): (
            Vec<String>,
            Option<String>,
            Option<(
                Vec<(
                    semantic_vocabulary::StructuralTypeId,
                    terminal_psi::StructuralAccess,
                )>,
                Option<semantic_vocabulary::StructuralTypeId>,
            )>,
        ) = if is_direct_physical {
            if let Some((param_names, result_name, abi_params, abi_result)) =
                visible_entry_signature
                    .as_ref()
                    .filter(|(params, _, _, _)| params.len() == entry.physical_parameters.len())
            {
                (
                    param_names.clone(),
                    result_name.clone(),
                    Some((abi_params.clone(), *abi_result)),
                )
            } else {
                (
                    entry
                        .physical_parameters
                        .iter()
                        .map(|param| param.name.clone())
                        .collect(),
                    entry.physical_result.map(|result| result.name.clone()),
                    None,
                )
            }
        } else if is_linux_cli {
            (vec![cli_arg_type.clone().unwrap_or_default()], None, None)
        } else if entry.entry_schema == semantic_vocabulary::ProgramEntrySchema::HostedApplication {
            (Vec::new(), None, Some((Vec::new(), None)))
        } else if let Some((param_names, result_name, abi_params, abi_result)) =
            visible_entry_signature
                .as_ref()
                .filter(|(params, result, _, _)| params.len() == 2 && result.is_none())
        {
            (
                param_names.clone(),
                result_name.clone(),
                Some((abi_params.clone(), *abi_result)),
            )
        } else {
            (Vec::new(), None, None)
        };
        fn physical_type(param: &PhysicalEntryType) -> (&str, Option<PhysicalArrivalStorage>) {
            (param.name.as_str(), Some(param.storage))
        }
        let physical_params: Vec<_> = entry
            .physical_parameters
            .iter()
            .map(physical_type)
            .collect();
        let semantic_params: Vec<_> = semantic_param_names
            .iter()
            .map(|name| (name.as_str(), None))
            .collect();
        let arrivals = std::iter::once((
            entry.semantic_arrival_requirement,
            semantic_params.as_slice(),
            semantic_result_name.as_deref().map(|name| (name, None)),
        ))
        .chain(
            entry
                .physical_arrival_requirement
                .filter(|&name| name != entry.semantic_arrival_requirement)
                .map(|name| {
                    (
                        name,
                        physical_params.as_slice(),
                        entry.physical_result.map(physical_type),
                    )
                }),
        );
        let declaration_id = identities.intern(&entry.schema_identity());
        let application_id = identities.intern(entry.boundary_schema);
        if !elaboration
            .module
            .interfaces
            .service_schemas
            .iter()
            .any(|row| row.declaration == declaration_id && row.application == application_id)
        {
            let owner_package = entry.custody.package_identity();
            let mut surface = service_surface::ServiceSurface::default();
            let trait_name = surface.identities.intern(entry.boundary_schema);
            surface.trait_name = trait_name;
            surface.trait_package_identity = owner_package;
            for (requirement, params, result) in arrivals.clone() {
                let semantic_vocabulary::RequirementName {
                    owner,
                    method: name,
                } = semantic_vocabulary::RequirementName::parse(requirement)
                    .ok_or("program entry lost its declared requirement identity")?;
                let req_id = surface.identities.intern(requirement);
                if surface
                    .methods
                    .iter()
                    .any(|method| method.requirement_identity == req_id)
                {
                    continue;
                }
                let format_surface_type =
                    |(raw, storage): (&str, Option<PhysicalArrivalStorage>)| {
                        if !raw.is_empty()
                            && matches!(
                                storage,
                                Some(PhysicalArrivalStorage::Scalar(ty))
                                    if arrival_integer(ty, address_type).is_some()
                            )
                        {
                            format!("named(name({raw}))")
                        } else {
                            raw.to_owned()
                        }
                    };
                let formatted_params: Vec<String> =
                    params.iter().copied().map(format_surface_type).collect();
                let formatted_result = result.map(format_surface_type);
                let parameter_type_identities: Vec<_> = formatted_params
                    .iter()
                    .map(|param| surface.identities.intern(param))
                    .collect();
                let param_refs: Vec<&str> = formatted_params.iter().map(String::as_str).collect();
                let declared_type_signature =
                    declared_service_signature(&param_refs, formatted_result.as_deref())?;
                let result_type_identity = formatted_result
                    .as_deref()
                    .map(|name| surface.identities.intern(name))
                    .unwrap_or_default();
                surface.methods.push(service_surface::ServiceMethod {
                    name: name.into(),
                    requirement_owner: owner.into(),
                    requirement_identity: req_id,
                    parameter_count: params.len(),
                    has_result: result.is_some(),
                    parameter_type_identities,
                    result_type_identity,
                    declared_type_signature,
                    entry_claims: Vec::new(),
                    ..Default::default()
                });
            }
            let surface = complete_receiver(surface)?;
            elaboration.module.interfaces.service_schemas.push(
                terminal_psi::TerminalServiceSchema {
                    declaration: declaration_id,
                    application: application_id,
                    surface: std::sync::Arc::new(surface),
                },
            );
        }

        if let Some(policy_machine) = entry.policy_machine
            && let Some(policy_decl_id) = elaboration
                .module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_declaration(terminal_psi::TargetMachineCallable::Machine(policy_machine))
        {
            let mut signature_ids = Vec::new();
            for (requirement, names, result) in arrivals {
                let declaring_owner = semantic_vocabulary::RequirementName::parse(requirement)
                    .ok_or("program entry lost its declared requirement identity")?
                    .owner;
                let id = semantic_vocabulary::CallingAbiIdentity {
                    requirement_identity: requirement.into(),
                    declaring_application: declaring_owner.into(),
                    operands: Vec::new(),
                }
                .id();
                signature_ids.push(id);
                if elaboration
                    .module
                    .interfaces
                    .calling_abi_signatures
                    .iter()
                    .any(|row| row.id == id)
                {
                    continue;
                }
                let declaring_application_id = identities.intern(declaring_owner);
                let req_id_for_abi = identities.intern(requirement);
                let matching_boundaries: Vec<_> = elaboration
                    .module
                    .interfaces
                    .boundary_machines
                    .iter()
                    .filter(|row| row.identity == req_id_for_abi)
                    .map(|row| row.id)
                    .collect();
                let physical_boundary_abi =
                    if Some(requirement) == entry.physical_arrival_requirement {
                        matching_boundaries
                            .first()
                            .and_then(|&bid| {
                                terminal_psi::find_boundary_machine(
                                    &elaboration.module.interfaces.boundary_machines,
                                    bid,
                                )
                            })
                            .cloned()
                    } else {
                        None
                    };
                let (parameters, result, formals) = if requirement
                    == entry.semantic_arrival_requirement
                    && let Some((ref abi_params, abi_result)) = semantic_abi_override
                {
                    let parameters = abi_params
                        .iter()
                        .map(
                            |&(structural_type, access)| terminal_psi::CallingAbiParameter {
                                structural_type,
                                callback_backing: Some(structural_type),
                                access,
                            },
                        )
                        .collect();
                    let formals = (0..abi_params.len())
                        .map(|ordinal| terminal_psi::CallingRuntimeFormal {
                            identity: semantic_vocabulary::NativeParameterId::new(
                                (ordinal as u64) + 1,
                            )
                            .expect("nonzero param"),
                            native_ordinal: ordinal as u32,
                        })
                        .collect();
                    (parameters, abi_result, formals)
                } else if let Some(ref boundary_abi) = physical_boundary_abi {
                    let mut intern_scalar_type = |scalar: semantic_vocabulary::ScalarType| {
                        let name = format_scalar_carrier_name(scalar);
                        ensure_side_table_structural_scalar(
                            &mut elaboration.module.types.structural_types,
                            &mut identities,
                            scalar,
                            &name,
                        )
                    };
                    let mut scalar_idx = 0usize;
                    let mut struct_idx = 0usize;
                    let mut parameters = Vec::with_capacity(boundary_abi.parameter_order.len());
                    let mut formals = Vec::with_capacity(boundary_abi.parameter_order.len());
                    for (ordinal, kind) in boundary_abi.parameter_order.iter().enumerate() {
                        let (structural_type, access) = match kind {
                            terminal_psi::BoundaryParameterKind::Scalar => {
                                let scalar = boundary_abi.scalar_parameters[scalar_idx];
                                scalar_idx += 1;
                                (
                                    intern_scalar_type(scalar),
                                    terminal_psi::StructuralAccess::Owned,
                                )
                            }
                            terminal_psi::BoundaryParameterKind::Structural => {
                                let param = &boundary_abi.structural_parameters[struct_idx];
                                struct_idx += 1;
                                (param.structural_type, param.access)
                            }
                        };
                        parameters.push(terminal_psi::CallingAbiParameter {
                            structural_type,
                            callback_backing: Some(structural_type),
                            access,
                        });
                        formals.push(terminal_psi::CallingRuntimeFormal {
                            identity: semantic_vocabulary::NativeParameterId::new(
                                (ordinal as u64) + 1,
                            )
                            .expect("nonzero param"),
                            native_ordinal: ordinal as u32,
                        });
                    }
                    let result = match &boundary_abi.result {
                        terminal_psi::BoundaryMachineResult::Unit => None,
                        terminal_psi::BoundaryMachineResult::Scalar(scalar_result) => {
                            Some(intern_scalar_type(scalar_result.scalar_type))
                        }
                        terminal_psi::BoundaryMachineResult::Structural(structural_result) => {
                            Some(structural_result.structural_type)
                        }
                    };
                    (parameters, result, formals)
                } else {
                    if is_direct_physical {
                        return Err("direct program arrival has no typed machine signature");
                    }
                    let mut storage_type_with_access =
                        |(name, storage): (&str, Option<PhysicalArrivalStorage>)|
                         -> Result<_, &'static str> {
                            if let Some(storage) = storage {
                                let (integer, access) = match storage {
                                    PhysicalArrivalStorage::Scalar(ty)
                                    | PhysicalArrivalStorage::TransparentScalar(ty) => (
                                        arrival_integer(ty, address_type).ok_or(
                                            "physical arrival has no supported scalar storage",
                                        )?,
                                        terminal_psi::StructuralAccess::Owned,
                                    ),
                                    PhysicalArrivalStorage::ThinReference(access) => {
                                        (address_type, access)
                                    }
                                    PhysicalArrivalStorage::Unsupported => {
                                        return Err(
                                            "physical arrival has no supported scalar storage",
                                        );
                                    }
                                };
                                let storage = ensure_side_table_structural_scalar(
                                    &mut elaboration.module.types.structural_types,
                                    &mut identities,
                                    semantic_vocabulary::ScalarType::Integer(integer),
                                    name,
                                );
                                return Ok((storage, access));
                            }
                            if !is_linux_cli {
                                return Err("semantic arrival has no typed storage");
                            }
                            use semantic_vocabulary::{IntegerSign, ScalarType};
                            let storage = if let Some((existing_id, _)) = existing_cli_type {
                                existing_id
                            } else {
                                let byte_ty = ensure_side_table_structural_scalar(
                                    &mut elaboration.module.types.structural_types,
                                    &mut identities,
                                    ScalarType::Integer(
                                        IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                                    ),
                                    "u8",
                                );
                                let inner_id = semantic_vocabulary::StructuralTypeId::new(
                                    (elaboration.module.types.structural_types.len() as u64) + 1,
                                )
                                .expect("non-zero structural type id");
                                elaboration.module.types.structural_types.push(
                                    terminal_psi::StructuralTypeDeclaration {
                                        declaration_identity:
                                            terminal_psi::TerminalIdentityIndex::ABSENT,
                                        quotient_carrier: None,
                                        id: inner_id,
                                        identity: identities.intern("@[u8]"),
                                        owns_linear_claim: false,
                                        multiplicity:
                                            terminal_psi::StructuralMultiplicity::Unrestricted,
                                        no_code_affine_cleanup: true,
                                        descriptor_cleanup: true,
                                        has_erased_lifetimes: false,
                                        nominal_cleanup: None,
                                        shape: terminal_psi::StructuralTypeShape::ElementView {
                                            element: byte_ty,
                                            access: Some(
                                                terminal_psi::StructuralAccess::SharedBorrow,
                                            ),
                                        },
                                        scalar_restriction: None,
                                        requires: Vec::new(),
                                    },
                                );
                                let outer_id = semantic_vocabulary::StructuralTypeId::new(
                                    (elaboration.module.types.structural_types.len() as u64) + 1,
                                )
                                .expect("non-zero structural type id");
                                elaboration.module.types.structural_types.push(
                                    terminal_psi::StructuralTypeDeclaration {
                                        declaration_identity:
                                            terminal_psi::TerminalIdentityIndex::ABSENT,
                                        quotient_carrier: None,
                                        id: outer_id,
                                        identity: identities.intern(name),
                                        owns_linear_claim: false,
                                        multiplicity:
                                            terminal_psi::StructuralMultiplicity::Unrestricted,
                                        no_code_affine_cleanup: true,
                                        descriptor_cleanup: true,
                                        has_erased_lifetimes: false,
                                        nominal_cleanup: None,
                                        shape: terminal_psi::StructuralTypeShape::ElementView {
                                            element: inner_id,
                                            access: Some(
                                                terminal_psi::StructuralAccess::SharedBorrow,
                                            ),
                                        },
                                        scalar_restriction: None,
                                        requires: Vec::new(),
                                    },
                                );
                                outer_id
                            };
                            Ok((storage, terminal_psi::StructuralAccess::SharedBorrow))
                        };
                    let result = result
                        .map(&mut storage_type_with_access)
                        .transpose()?
                        .map(|(storage, _)| storage);
                    let mut parameters = Vec::with_capacity(names.len());
                    let mut formals = Vec::with_capacity(names.len());
                    for (ordinal, &name) in names.iter().enumerate() {
                        let (structural_type, access) = storage_type_with_access(name)?;
                        parameters.push(terminal_psi::CallingAbiParameter {
                            structural_type,
                            callback_backing: Some(structural_type),
                            access,
                        });
                        formals.push(terminal_psi::CallingRuntimeFormal {
                            identity: semantic_vocabulary::NativeParameterId::new(
                                (ordinal as u64) + 1,
                            )
                            .expect("nonzero param"),
                            native_ordinal: ordinal as u32,
                        });
                    }
                    (parameters, result, formals)
                };
                for matched_boundary in matching_boundaries {
                    if !elaboration
                        .module
                        .interfaces
                        .calling_signatures
                        .iter()
                        .any(|row| row.boundary == matched_boundary)
                    {
                        elaboration.module.interfaces.calling_signatures.push(
                            terminal_psi::CallingSignatureDeclaration {
                                boundary: matched_boundary,
                                application: Ok(id),
                            },
                        );
                    }
                }
                elaboration
                    .module
                    .interfaces
                    .calling_signatures
                    .sort_unstable_by_key(|row| row.boundary);
                elaboration.module.interfaces.calling_abi_signatures.push(
                    terminal_psi::CallingAbiDeclaration {
                        id,
                        requirement_identity: req_id_for_abi,
                        declaring_application: declaring_application_id,
                        operands: Vec::new(),
                        formals: Vec::new(),
                        default_eligible: true,
                        physical_owner: Ok(
                            semantic_vocabulary::CallingDeclarationOwner::TopLevelRequirement,
                        ),
                        storage: Ok(terminal_psi::CallingAbiStorage {
                            parameters,
                            result,
                            telescope: terminal_psi::CallingSignatureTelescope {
                                parameters: formals,
                                binders: Vec::new(),
                                direct_callbacks: Vec::new(),
                            },
                        }),
                    },
                );
            }

            elaboration
                .module
                .interfaces
                .calling_abi_signatures
                .sort_unstable_by_key(|row| row.id);
            elaboration.calling_policy_requests.push(
                terminal_check_tables::program::LoweredCallingPolicyRequest {
                    origin: entry.calling_origin.clone(),
                    request: terminal_psi::CallingPolicyRequest {
                        declaration: Ok(declaration_id),
                        display_name: entry.boundary_schema.into(),
                        instances: Ok(vec![terminal_psi::CallingPolicyInstance {
                            declaring_application: application_id,
                            policy_declaration: Ok(policy_decl_id),
                            policy: Ok(terminal_psi::TargetMachineCallable::Machine(
                                policy_machine,
                            )),
                            signatures: Ok(signature_ids),
                        }]),
                    },
                },
            );
        }

        elaboration.module.interfaces.program_entry_contracts.push(
            terminal_psi::TerminalProgramEntryContract {
                target: entry.target_name.into(),
                entry: entry.entry_machine.unwrap_or(entry_machine),
                schema_declaration: declaration_id,
                schema_application: application_id,
                physical_source_digest: entry.physical_source_digest,
            },
        );
        seen_targets.push(entry.target_name);
    }
    elaboration
        .module
        .interfaces
        .calling_abi_signatures
        .sort_unstable_by_key(|row| row.id);
    elaboration.module.identities = identities.build();
    Ok(())
}

/// Builds Stage 06 [`terminal_check_tables::compilation::CallableArrivalWitness`]
/// checks for every bound program entry whose lowered machine carries entry
/// `requires` clauses. Each witness constructs a minimal arrival caller that
/// invokes the bound entry with no extra premises so Stage 06 discharges its
/// `CallRequirement` obligations through the ordinary kernel.
pub fn build_side_table_entry_arrival_witnesses(
    elaboration: &Elaboration,
    entries: &[(String, MachineId, source_admission::RetainedDeclaration)],
) -> Vec<Checked<terminal_check_tables::compilation::CallableArrivalWitness>> {
    use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, OperationId};
    use terminal_check_tables::compilation::CallableArrivalWitness;
    use terminal_check_tables::edges::{Actual, Callee, Destination, EdgeRow, InvocationRow};
    use terminal_check_tables::names::MachineNames;
    use terminal_check_tables::obligations::{ObligationKind, ObligationRow};
    use terminal_check_tables::program::{MachineSources, SourceOrigin, Unpositioned};
    use terminal_check_tables::values::{ValueOrigin, ValueRow};
    use terminal_check_tables::{MachineTables, ProgramPoint};

    let mut witnesses = Vec::new();
    let mut seen_callees: Vec<MachineId> = Vec::new();
    for (slot, callee_id, retained) in entries {
        if seen_callees.contains(callee_id) {
            continue;
        }
        let Some(callee_machine) = elaboration.module.machine(*callee_id) else {
            continue;
        };
        let clause_count = callee_machine.contract.requires.len();
        if clause_count == 0 {
            continue;
        }
        if !callee_machine.contract.structural_parameters.is_empty()
            || !callee_machine.contract.erased_scalar_formals.is_empty()
            || !callee_machine.contract.erased_proof_formals.is_empty()
            || matches!(
                callee_machine.contract.result,
                terminal_psi::TerminalMachineResult::Structural(_)
            )
        {
            continue;
        }
        seen_callees.push(*callee_id);

        let mut witness_elab = elaboration.clone();
        let old_count = witness_elab.module.machines.len();
        let Some(caller_id) = MachineId::new((old_count + 1) as u64) else {
            continue;
        };
        for machine_index in 1..=old_count {
            if let Some(id) = MachineId::new(machine_index as u64)
                && !witness_elab.requirements.contains(&id)
            {
                witness_elab.requirements.push(id);
            }
        }

        let block_id = BlockId::new(1).expect("nonzero block id");
        let op_id = OperationId::new(1).expect("nonzero operation id");
        let edge_id = EdgeId::new(1).expect("nonzero edge id");
        let mut caller_tables = MachineTables::default();
        let mut formal_decls = Vec::with_capacity(callee_machine.contract.parameters.len());
        let mut argument_values = Vec::with_capacity(callee_machine.contract.parameters.len());
        let mut actuals = Vec::with_capacity(callee_machine.contract.parameters.len());
        for (position, parameter_declaration) in
            callee_machine.contract.parameters.iter().enumerate()
        {
            let formal_value = caller_tables.values.push(ValueRow {
                scalar_type: parameter_declaration.scalar_type,
                origin: ValueOrigin::MachineParameter {
                    position: position as u32,
                },
                rigid: None,
            });
            formal_decls.push(terminal_psi::ValueDeclaration {
                id: formal_value,
                scalar_type: parameter_declaration.scalar_type,
                qualifications: parameter_declaration.qualifications,
                secrecy: semantic_vocabulary::ScalarSecrecy::Public,
            });
            argument_values.push(formal_value);
            actuals.push(Actual::Value(formal_value));
        }

        let invocation_id = caller_tables.invocations.push(InvocationRow {
            required_contract: None,
            site: InvocationSite::Operation(op_id),
            callee: Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(
                *callee_id,
            )),
            actuals: actuals.into(),
            requirements: Default::default(),
        });
        let mut req_obligations = Vec::with_capacity(clause_count);
        for clause in 0..clause_count {
            let ob = caller_tables.obligations.push(ObligationRow {
                kind: ObligationKind::CallRequirement {
                    invocation: invocation_id,
                    clause: clause as u32,
                },
                created_at: ProgramPoint::BlockEntry(block_id),
            });
            req_obligations.push(ob);
        }
        if let Some(row) = caller_tables.invocations.get_mut(invocation_id) {
            row.requirements = req_obligations.clone().into();
        }
        let _ = caller_tables.edges.push(EdgeRow {
            source: block_id,
            destination: Destination::Return,
            dispositions: Default::default(),
        });

        let (op_result, op_kind) = match callee_machine.contract.result {
            terminal_psi::TerminalMachineResult::Scalar(ret_decl) => {
                let ret_val = caller_tables.values.push(ValueRow {
                    scalar_type: ret_decl.scalar_type,
                    origin: ValueOrigin::Operation(op_id),
                    rigid: None,
                });
                (
                    terminal_psi::OperationResult::Scalar(terminal_psi::ValueDeclaration {
                        id: ret_val,
                        scalar_type: ret_decl.scalar_type,
                        qualifications: ret_decl.qualifications,
                        secrecy: semantic_vocabulary::ScalarSecrecy::Public,
                    }),
                    terminal_psi::OperationKind::Call {
                        callee: *callee_id,
                        arguments: (argument_values).into(),
                        erased_arguments: terminal_psi::ThinList::new(),
                        erased_proof_arguments: terminal_psi::ThinList::new(),
                        requirement_obligations: (req_obligations).into(),
                        crash_continuations: terminal_psi::ThinList::new(),
                    },
                )
            }
            terminal_psi::TerminalMachineResult::Unit
            | terminal_psi::TerminalMachineResult::Structural(_) => (
                terminal_psi::OperationResult::Unit,
                terminal_psi::OperationKind::CallUnit {
                    callee: *callee_id,
                    arguments: (argument_values).into(),
                    erased_arguments: terminal_psi::ThinList::new(),
                    erased_proof_arguments: terminal_psi::ThinList::new(),
                    structural_arguments: terminal_psi::ThinList::new(),
                    claim_transfers: terminal_psi::ThinList::new(),
                    requirement_obligations: (req_obligations).into(),
                    crash_continuations: terminal_psi::ThinList::new(),
                },
            ),
        };

        let mut block = terminal_psi::Block::plain(
            block_id,
            formal_decls,
            terminal_psi::Terminator::ReturnUnit {
                edge: edge_id,
                cleanup_actions: terminal_psi::ThinList::new(),
            },
        );
        block.operations.push(terminal_psi::Operation {
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            id: op_id,
            result: op_result,
            kind: op_kind,
        });

        let mut caller_contract = callee_machine.contract.clone();
        caller_contract.result = terminal_psi::TerminalMachineResult::Unit;
        caller_contract.requires.clear();
        caller_contract.ensures.clear();

        let caller_machine = terminal_psi::TerminalMachine {
            call_formations: vec![terminal_psi::CallFormation {
                site: terminal_psi::CallSite::Operation(op_id),
                acknowledgement: terminal_psi::CallAcknowledgement::default(),
                tail_callee: None,
            }]
            .into(),
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::default(),
            assembly_verbatim: false,
            id: caller_id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block_id,
            blocks: vec![block].into(),
            contract: caller_contract,
        };

        let declared = elaboration
            .names
            .get(*callee_id)
            .and_then(|names| names.declared);
        let origin = declared
            .map(SourceOrigin::Authored)
            .unwrap_or(SourceOrigin::Unpositioned(Unpositioned::SpanAbsent));
        let mut caller_sources = MachineSources::default();
        caller_sources.blocks.push(origin);
        caller_sources.operations.push(origin);
        caller_sources.edges.push(origin);
        for _ in 0..clause_count {
            caller_sources.obligations.push(origin);
        }
        let caller_names = MachineNames {
            machine: Box::from(slot.as_str()),
            declared,
            ..MachineNames::default()
        };

        witness_elab.module.machines.push(caller_machine);
        witness_elab.tables.machines.push(caller_tables);
        witness_elab.sources.push(caller_sources);
        witness_elab.names.push(caller_names);
        witness_elab.module.entry = Some(semantic_vocabulary::TargetMachineCallable::Machine(
            caller_id,
        ));

        witnesses.push(Ok(CallableArrivalWitness {
            slot: Box::from(slot.as_str()),
            semantic_schema: retained.clone(),
            requirement: retained.clone(),
            implementation: retained.clone(),
            callee_requirement: None,
            elaboration: witness_elab,
            required_inputs: Vec::new(),
            supplied_inputs: Vec::new(),
            nominal_premises: Vec::new(),
            members: arena::Arena::default(),
            address_model: None,
        }));
    }
    witnesses
}
