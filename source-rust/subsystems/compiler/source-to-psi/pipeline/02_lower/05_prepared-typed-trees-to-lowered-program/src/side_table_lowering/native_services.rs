//! Build capture and Product lowering commit independently to the same
//! declaration. A selected method retains the other methods of its receiver.
use super::{Elaboration, SyntaxTrees, ensure_side_table_structural_scalar};
use service_surface::{ServiceMethod, ServiceReceiverApplication, ServiceSurface};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

pub(super) fn declared_type(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
) -> Result<String, &'static str> {
    if !reference.is_valid() {
        return Err("native requirement lost its declared type");
    }
    let nested = |reference| declared_type(syntax, reference);
    Ok(match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(name) => name.as_str(syntax).to_owned(),
        TypeReferenceNode::Reference {
            access,
            referee,
            lifetime,
        } => {
            let mode = match access {
                language_core::ReferenceAccess::Shared => "",
                language_core::ReferenceAccess::Mutable => "mutable ",
                language_core::ReferenceAccess::WriteOnly => "write ",
            };
            let lifetime = lifetime
                .as_ref()
                .map(|name| format!("{} ", name.as_str(syntax)))
                .unwrap_or_default();
            format!("@{lifetime}{mode}{}", nested(*referee)?)
        }
        TypeReferenceNode::Slice { element_type } => format!("[{}]", nested(*element_type)?),
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => format!(
            "[{}; {}]",
            nested(*element_type)?,
            length.display_name(syntax)
        ),
        TypeReferenceNode::Generic {
            base_name,
            lifetime_arguments,
            arguments,
        } => {
            let mut names = lifetime_arguments
                .iter()
                .map(|name| name.as_str(syntax).to_owned())
                .collect::<Vec<_>>();
            for &argument in syntax.type_references.type_reference_handles(*arguments) {
                names.push(nested(argument)?);
            }
            format!("{}<{}>", base_name.as_str(syntax), names.join(", "))
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let domains = syntax
                .type_references
                .constraints(*constraints)
                .iter()
                .map(|domain| domain.name.as_str(syntax))
                .collect::<Vec<_>>();
            format!("{} in {}", nested(*base_type)?, domains.join(" + "))
        }
        TypeReferenceNode::Unit => "unit".to_owned(),
        _ => return Err("native requirement has an unsupported declared type"),
    })
}

pub fn native_service_surface(
    syntax: &SyntaxTrees,
    definition: &syntax_trees::item::TraitDefinition,
) -> Result<ServiceSurface, &'static str> {
    if !definition.is_boundary {
        return Err("native service must be a boundary trait");
    }
    let owner = definition.name.as_str(syntax);
    let mut surface = ServiceSurface::default();
    let trait_name = surface.identities.intern(owner);
    surface.trait_name = trait_name;
    let mut requirement_identities = Vec::new();
    for &handle in syntax.items.state_signatures(definition.machines) {
        let signature = syntax.items.state_signature(handle);
        let name = signature.name.as_str(syntax);
        let requirement_identity = surface.identities.intern(&format!("{owner}::{name}"));
        let parameters = syntax
            .items
            .state_parameters(signature.parameters)
            .iter()
            .map(|&handle| syntax.items.state_parameter(handle))
            .filter(|parameter| parameter.relevance != language_core::BindingRelevance::Erased)
            .map(|parameter| declared_type(syntax, parameter.type_reference))
            .collect::<Result<Vec<_>, _>>()?;
        let result = signature
            .return_type
            .is_valid()
            .then(|| declared_type(syntax, signature.return_type))
            .transpose()?;
        let declared_type_signature = service_surface::declared_type_signature(
            parameters.iter(),
            result.as_deref().unwrap_or("unit"),
        )?;
        let mut service_reach = Vec::new();
        for &reference in syntax
            .type_references
            .type_reference_handles(signature.service_reaches)
        {
            let path = declared_type(syntax, reference)?;
            let leaf = path.rsplit("::").next().ok_or("missing service reach")?;
            if leaf != "none" {
                service_reach.push(leaf.to_owned());
            }
        }
        service_reach.sort_unstable();
        service_reach.dedup();
        surface.methods.push(ServiceMethod {
            name: name.to_owned(),
            requirement_owner: owner.to_owned(),
            requirement_identity,
            parameter_count: parameters.len(),
            parameter_type_identities: parameters
                .iter()
                .map(|text| surface.identities.intern(text))
                .collect(),
            has_result: result.is_some(),
            result_type_identity: result
                .as_deref()
                .map(|text| surface.identities.intern(text))
                .unwrap_or_default(),
            declared_type_signature,
            service_reach,
            may_suspend: signature.suspends,
            may_block: signature.blocks,
            admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
            terminates_guarantee: signature.terminates_guarantee,
            ..Default::default()
        });
        requirement_identities.push(requirement_identity);
    }
    requirement_identities.sort_unstable_by(|left, right| {
        surface
            .identity_text(*left)
            .cmp(surface.identity_text(*right))
    });
    surface
        .receiver_applications
        .push(ServiceReceiverApplication {
            application: trait_name,
            trait_name,
            trait_package_identity: None,
            argument_identities: Vec::new(),
            lifetime_argument_identities: Vec::new(),
            requirement_identities,
        });
    surface.validate_receiver_applications()?;
    Ok(surface)
}

pub fn attach_native_services(
    elaboration: &mut Elaboration,
    surfaces: &[(ServiceSurface, Vec<&str>)],
) -> Result<(), &'static str> {
    if surfaces.is_empty() {
        return Ok(());
    }
    let module = &mut elaboration.module;
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    use semantic_vocabulary::{
        BoundaryRequirementKind, CallingDeclarationOwner, CallingSignatureId, NativeParameterId,
        ServiceId,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineResult, BoundaryParameterKind,
        CallingAbiDeclaration, CallingAbiParameter, CallingAbiStorage, CallingRuntimeFormal,
        CallingSignatureDeclaration, CallingSignatureTelescope, CheckedBoundaryExecution,
        ServiceDeclaration, StructuralAccess, TerminalServiceSchema,
    };

    let boundary_count = module.interfaces.boundary_machines.len();
    let mut updated_services = false;
    let mut updated_schemas = false;
    let mut updated_calling = false;

    for boundary_index in 0..boundary_count {
        let (
            boundary_id,
            owner_declaration,
            requirement_text,
            owner_name,
            method_name,
            parameter_order,
            scalar_parameters,
            structural_parameters,
            result,
        ) = {
            let boundary = &module.interfaces.boundary_machines[boundary_index];
            if boundary.kind != BoundaryRequirementKind::Trait
                || boundary.role != BoundaryDeclarationRole::Callable
                || boundary.numeric_intrinsic.is_some()
                || boundary.owning_service.is_some()
            {
                continue;
            }
            let Some(declaration) = boundary.declaration.as_ref() else {
                continue;
            };
            if declaration.execution != CheckedBoundaryExecution::Provider
                || !declaration.method_arguments.is_empty()
                || declaration.source.specialization.is_some()
            {
                continue;
            }
            let Some(requirement_text) = identities.text(boundary.identity) else {
                continue;
            };
            let Some((owner_name, method_name)) = requirement_text.rsplit_once("::") else {
                continue;
            };
            if owner_name.is_empty() || method_name.is_empty() {
                continue;
            }
            (
                boundary.id,
                boundary.owner.identity(),
                requirement_text.to_owned(),
                owner_name.to_owned(),
                method_name.to_owned(),
                boundary.parameter_order.clone(),
                boundary.scalar_parameters.clone(),
                boundary.structural_parameters.clone(),
                boundary.result.clone(),
            )
        };

        let mut matching = surfaces
            .iter()
            .filter(|(surface, selected)| {
                surface.identity_text(surface.trait_name) == owner_name
                    && selected.contains(&method_name.as_str())
            })
            .map(|(surface, _)| surface);
        let Some(surface) = matching.next() else {
            continue;
        };
        if matching.next().is_some() {
            return Err("native requirement has competing receivers");
        }
        let method = surface
            .methods
            .iter()
            .find(|method| method.name == method_name)
            .ok_or("missing native service method")?;
        if method.parameter_count != parameter_order.len() {
            return Err("native declaration lost a parameter");
        }
        let service_identity = identities.intern(&owner_name);
        let service_id = if let Some(existing) = module
            .interfaces
            .services
            .iter()
            .find(|service| service.identity == service_identity)
        {
            existing.id
        } else {
            let next_raw = module
                .interfaces
                .services
                .iter()
                .map(|service| service.id.get())
                .max()
                .unwrap_or(0)
                + 1;
            let allocated = ServiceId::new(next_raw).expect("nonzero service id");
            module.interfaces.services.push(ServiceDeclaration {
                id: allocated,
                identity: service_identity,
                parents: Vec::new(),
            });
            updated_services = true;
            allocated
        };
        module.interfaces.boundary_machines[boundary_index].owning_service = Some(service_id);
        let declaration = module.interfaces.boundary_machines[boundary_index]
            .declaration
            .as_mut()
            .ok_or("missing native declaration")?;
        declaration.service_declaration = surface.declaration_commitment();
        if !module.interfaces.service_schemas.iter().any(|schema| {
            schema.declaration == owner_declaration && schema.application == service_identity
        }) {
            module
                .interfaces
                .service_schemas
                .push(TerminalServiceSchema {
                    declaration: owner_declaration,
                    application: service_identity,
                    surface: std::sync::Arc::new(surface.clone()),
                });
            updated_schemas = true;
        }
        let abi_id = CallingSignatureId::for_application(
            &requirement_text,
            &owner_name,
            std::iter::empty::<(u32, semantic_vocabulary::CallingOperandKind, &str)>(),
        );
        if !module
            .interfaces
            .calling_abi_signatures
            .iter()
            .any(|row| row.id == abi_id)
        {
            let mut scalar_iter = scalar_parameters.iter().copied();
            let mut structural_iter = structural_parameters.iter();
            let mut abi_parameters = Vec::with_capacity(parameter_order.len());
            let mut abi_formals = Vec::with_capacity(parameter_order.len());

            for (parameter_index, kind) in parameter_order.iter().enumerate() {
                match kind {
                    BoundaryParameterKind::Scalar => {
                        let Some(scalar) = scalar_iter.next() else {
                            return Err("native requirement lost ABI storage");
                        };
                        let scalar_name =
                            terminal_semantics::calls::owned_activation::scalar_identity(scalar)
                                .ok_or("missing native scalar type")?;
                        let structural_type = ensure_side_table_structural_scalar(
                            module,
                            &mut identities,
                            scalar,
                            &scalar_name,
                        );
                        abi_parameters.push(CallingAbiParameter {
                            structural_type,
                            callback_backing: Some(structural_type),
                            access: StructuralAccess::Owned,
                        });
                    }
                    BoundaryParameterKind::Structural => {
                        let Some(parameter) = structural_iter.next() else {
                            return Err("native requirement lost ABI storage");
                        };
                        abi_parameters.push(CallingAbiParameter {
                            structural_type: parameter.structural_type,
                            callback_backing: Some(parameter.structural_type),
                            access: parameter.access,
                        });
                    }
                }
                abi_formals.push(CallingRuntimeFormal {
                    identity: NativeParameterId::new((parameter_index as u64) + 1)
                        .expect("nonzero native parameter id"),
                    native_ordinal: parameter_index as u32,
                });
            }
            {
                let abi_result = match result {
                    BoundaryMachineResult::Unit => None,
                    BoundaryMachineResult::Scalar(qualified) => {
                        let scalar_name =
                            terminal_semantics::calls::owned_activation::scalar_identity(
                                qualified.scalar_type,
                            )
                            .ok_or("missing native scalar result")?;
                        Some(ensure_side_table_structural_scalar(
                            module,
                            &mut identities,
                            qualified.scalar_type,
                            &scalar_name,
                        ))
                    }
                    BoundaryMachineResult::Structural(structural) => {
                        Some(structural.structural_type)
                    }
                };
                let requirement_identity = identities.intern(&requirement_text);
                module
                    .interfaces
                    .calling_abi_signatures
                    .push(CallingAbiDeclaration {
                        id: abi_id,
                        requirement_identity,
                        declaring_application: service_identity,
                        operands: Vec::new(),
                        formals: Vec::new(),
                        default_eligible: true,
                        physical_owner: Ok(CallingDeclarationOwner::TopLevelRequirement),
                        storage: Ok(CallingAbiStorage {
                            parameters: abi_parameters,
                            result: abi_result,
                            telescope: CallingSignatureTelescope {
                                parameters: abi_formals,
                                binders: Vec::new(),
                                direct_callbacks: Vec::new(),
                            },
                        }),
                    });
                updated_calling = true;
            }
        }
        if module
            .interfaces
            .calling_abi_signatures
            .iter()
            .any(|row| row.id == abi_id)
            && !module
                .interfaces
                .calling_signatures
                .iter()
                .any(|row| row.boundary == boundary_id)
        {
            module
                .interfaces
                .calling_signatures
                .push(CallingSignatureDeclaration {
                    boundary: boundary_id,
                    application: Ok(abi_id),
                });
            updated_calling = true;
        }
    }

    if updated_services {
        module
            .interfaces
            .services
            .sort_unstable_by_key(|row| row.id);
    }
    if updated_schemas {
        module
            .interfaces
            .service_schemas
            .sort_unstable_by_key(|row| (row.declaration, row.application));
    }
    if updated_calling {
        module
            .interfaces
            .calling_abi_signatures
            .sort_unstable_by_key(|row| row.id);
        module
            .interfaces
            .calling_signatures
            .sort_unstable_by_key(|row| row.boundary);
    }
    module.identities = identities.build();
    Ok(())
}
