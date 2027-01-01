use super::super::{
    Arc, CompletedNativeSupply, Diagnostic, DriverRefusalKind, LoweredExport, LoweredRequirement,
    SideTableNativeBindingSelection, SideTableNativeBuildSupply, native_binding_declarations,
};

// Both a named function export and a callback address in exported data
// enter Omega without a caller that can receive an unwinding crash.
pub(in super::super) fn validate_foreign_crash_routes(
    module: &terminal_psi::Psi,
    exports: &[LoweredExport],
    data: &[checked_program_to_psi::ExportedDataObject],
) -> Result<(), Vec<Diagnostic>> {
    let functions = exports
        .iter()
        .map(|export| (export.machine, export.declaration_path.as_ref()));
    let callbacks = data.iter().flat_map(|object| {
        object
            .relocations
            .iter()
            .map(|relocation| (relocation.target_machine, object.declaration_path.as_ref()))
    });
    for (machine_id, path) in functions.chain(callbacks) {
        let machine = module.machine(machine_id).ok_or_else(|| {
            vec![
                Diagnostic::error(format!("foreign export `{path}` has no checked machine"))
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]
        })?;
        if machine
            .crash_routes
            .iter()
            .chain(machine.declared_crash_routes.iter().flatten())
            .any(|route| route.cause == semantic_vocabulary::CrashCause::Trap)
        {
            return Err(vec![Diagnostic::error(format!(
                "foreign export `{path}` may unwind `Trap` across foreign frames. Declare `crashes none` or use abort-only boundary handling."
            )).with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)]);
        }
        let has_unsized_bool_parameter = machine.parameters.iter().any(|parameter| {
            parameter.scalar_type == semantic_vocabulary::ScalarType::UnsizedBoolean
        }) || machine
            .structural_parameters
            .iter()
            .any(|parameter| structural_type_is_unsized_boolean(module, parameter.structural_type));
        if has_unsized_bool_parameter {
            return Err(vec![Diagnostic::error(format!(
                "foreign export `{path}` takes unsized `bool` across a foreign ABI boundary; use a sized Boolean such as `bool8`"
            ))
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)]);
        }
        let has_unsized_bool_result = match &machine.result {
            terminal_psi::TerminalMachineResult::Scalar(result) => {
                result.scalar_type == semantic_vocabulary::ScalarType::UnsizedBoolean
            }
            terminal_psi::TerminalMachineResult::Structural(result) => {
                structural_type_is_unsized_boolean(module, result.structural_type)
            }
            terminal_psi::TerminalMachineResult::Unit => false,
        };
        if has_unsized_bool_result {
            return Err(vec![Diagnostic::error(format!(
                "foreign export `{path}` returns unsized `bool` across a foreign ABI boundary; use a sized Boolean such as `bool8`"
            ))
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)]);
        }
    }
    Ok(())
}

fn structural_type_is_unsized_boolean(
    module: &terminal_psi::Psi,
    type_id: semantic_vocabulary::StructuralTypeId,
) -> bool {
    let Some(declaration) = module.structural_type(type_id) else {
        return false;
    };
    match declaration.shape {
        terminal_psi::StructuralTypeShape::PrimitiveScalar(
            semantic_vocabulary::ScalarType::UnsizedBoolean,
        ) => true,
        terminal_psi::StructuralTypeShape::Reference { referent, .. } => module
            .structural_type(referent)
            .is_some_and(|referent_decl| {
                matches!(
                    referent_decl.shape,
                    terminal_psi::StructuralTypeShape::PrimitiveScalar(
                        semantic_vocabulary::ScalarType::UnsizedBoolean
                    )
                )
            }),
        _ => false,
    }
}

/// Close each function-field application against its typed signature. All
/// methods on a receiver must commit to the same complete service surface.
pub(in super::super) fn seal_function_field_services(
    program: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    supplies: &mut [SideTableNativeBuildSupply],
) -> Result<(), Vec<Diagnostic>> {
    use syntax_trees::item::Item;
    let invalid = |reason: &str| {
        vec![
            Diagnostic::error(reason.to_owned())
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
        ]
    };
    if !supplies.iter().any(|supply| {
        matches!(
            supply.selection.locator,
            semantic_vocabulary::NativeBindingLocator::FunctionField(_)
        )
    }) {
        return Ok(());
    }
    for &handle in program.ast.root_item_handles() {
        let Item::Trait(definition) = program.ast.root_item(handle) else {
            continue;
        };
        let Some(owner) = program.resolved.item_symbol(&program.dense_index, handle) else {
            continue;
        };
        let mut applications = Vec::new();
        for supply in supplies
            .iter()
            .filter(|row| row.selection.resolved.requirement.owner == owner)
        {
            let semantic_vocabulary::NativeBindingLocator::FunctionField(selector) =
                &supply.selection.locator
            else {
                continue;
            };
            let requirement = supply.selection.resolved.requirement;
            let signature = program.ast.items.state_signature(requirement.signature);
            let position = usize::try_from(selector.table.declaration_position)
                .map_err(|_| invalid("function field parameter position overflow"))?;
            let parameter = program
                .ast
                .items
                .state_parameters(signature.parameters)
                .get(position)
                .ok_or_else(|| invalid("function field table parameter is absent"))?;
            let identities = super::super::member_identities::parameter_identities(
                program,
                files,
                definition,
                signature,
                program.ast.items.state_parameter(*parameter),
            )
            .map_err(|reason| invalid(&reason))?;
            if identities.requirement_application != selector.table.requirement_application
                || identities.parameter_identity != selector.table.parameter_identity
            {
                return Err(invalid(
                    "function field table differs from the selected native declaration",
                ));
            }
            validate_function_field_owner_and_member(
                program,
                files,
                program.ast.items.state_parameter(*parameter),
                selector,
            )
            .map_err(|reason| invalid(&reason))?;
            let application = String::from_utf8(identities.requirement_application)
                .map_err(|_| invalid("invalid native requirement application"))?;
            applications.push((requirement, application));
        }
        if applications.is_empty() {
            continue;
        }
        let mut selected = supplies
            .iter_mut()
            .filter(|row| row.selection.resolved.requirement.owner == owner);
        let Some(first) = selected.next() else {
            return Err(invalid("function field lost its selected service"));
        };
        let previous = first.selection.resolved.service.commitment();
        let application_keys: Vec<_> = applications
            .iter()
            .map(|(req, name)| (req.key(), name.clone()))
            .collect();
        let sealed = Arc::new(
            first
                .selection
                .resolved
                .service
                .with_applications(&application_keys)
                .map_err(invalid)?,
        );
        for supply in std::iter::once(first).chain(selected) {
            let selection = &mut supply.selection;
            if selection.resolved.service.commitment() != previous {
                return Err(invalid("inconsistent native service declarations"));
            }
            selection.resolved.service = Arc::clone(&sealed);
            if let native_binding_declarations::NativeBindingOrigin::Captured {
                service_declaration,
                requirement_identity,
                ..
            } = &mut selection.origin
            {
                if *service_declaration != previous {
                    return Err(invalid("captured native service commitment changed"));
                }
                *service_declaration = sealed.commitment();
                *requirement_identity = Box::from(selection.resolved.identity());
            }
        }
    }
    Ok(())
}

fn validate_function_field_owner_and_member(
    program: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    parameter: &syntax_trees::item::StateParameterNode,
    selector: &semantic_vocabulary::FunctionFieldBinding,
) -> Result<(), String> {
    use prepared_typed_trees_to_chi::side_table_lowering::declaration_identities;
    use symbol_resolved_trees::side_table::SymbolId;
    use syntax_trees::item::{DataMember, Item};
    use typed_trees::side_table::TypeKind;

    let Some(param_type) = program.type_reference_type(parameter.type_reference) else {
        return Err("function field table parameter lost its checked type".into());
    };
    let peeled = program.typed.type_pool.peel_references(param_type);
    if peeled == param_type {
        return Err("function field table parameter must borrow a record".into());
    }
    let subject =
        super::super::member_identities::authenticated_layout_subject(program, files, peeled)
            .unwrap_or(peeled);
    let Some(row) = program.typed.type_pool.row(subject) else {
        return Err("function field table parameter lost its record type".into());
    };
    let symbol = match row.kind {
        TypeKind::Data | TypeKind::GenericInstance => {
            SymbolId::new(row.data_first).ok_or("function field table lost its record symbol")?
        }
        _ => return Err("function field table parameter does not borrow a record".into()),
    };
    let mut matching_items = program
        .ast
        .root_item_handles()
        .iter()
        .copied()
        .filter(|&handle| {
            program.resolved.item_symbol(&program.dense_index, handle) == Some(symbol)
        });
    let (Some(item_handle), None) = (matching_items.next(), matching_items.next()) else {
        return Err("function field table lost its unique record declaration".into());
    };
    let Item::Data(owner_data) = program.ast.root_item(item_handle) else {
        return Err("function field table parameter does not borrow a data record".into());
    };
    let owner_name = owner_data.name.as_str(&program.ast);
    let (source, path) =
        declaration_identities::source_path(files, owner_data.name.source_span(), owner_name)?;
    let expected_owner = declaration_identities::declaration_identity(source, &path)?;
    if expected_owner.as_bytes() != selector.field.owner_identity.as_slice() {
        return Err(
            "function field selects a different field than the borrowed table parameter".into(),
        );
    }
    let mut matched_field = false;
    for member in program.ast.items.data_members(owner_data.members) {
        if let DataMember::Field(field) = member {
            let member_path = format!("{path}::{}", field.name.as_str(&program.ast));
            let expected_member =
                declaration_identities::declaration_identity(source, &member_path)?;
            if expected_member.as_bytes() == selector.field.member_identity.as_slice() {
                matched_field = true;
                break;
            }
        }
    }
    if !matched_field {
        return Err(
            "function field selects a different field than the borrowed table parameter".into(),
        );
    }
    Ok(())
}

pub(in super::super) fn complete_native_supplies(
    supplies: &[SideTableNativeBuildSupply],
    default_body_native_bindings: &[(
        prepared_typed_trees_to_chi::side_table_lowering::BoundaryRequirement,
        String,
        source_text::SourceSpan,
    )],
    lowered_requirements: &[LoweredRequirement],
    summary: &checked_program_to_psi::AcceptedTerminalSummary,
    formations: &[crate::declaration_selection::NativeBindingFormation],
) -> Result<Vec<CompletedNativeSupply>, Vec<Diagnostic>> {
    use native_binding_declarations::AppliedRequirementOperand;
    for (requirement, identity, source_span) in default_body_native_bindings {
        if lowered_requirements
            .iter()
            .any(|row| row.requirement == requirement.key())
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "native binding for `{identity}` cannot target a machine default or native-callback requirement",
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(*source_span),
            ]);
        }
    }
    supplies
        .iter()
        .map(|supply| {
            let mut boundaries = Vec::new();
            let mut checked_commitment = None;
            for row in lowered_requirements
                .iter()
                .filter(|row| row.requirement == supply.selection.resolved.requirement.key())
            {
                if !supply.selection.resolved.applied_operands.is_empty() {
                    let matches_operands = supply
                        .selection
                        .resolved
                        .applied_operands
                        .iter()
                        .enumerate()
                        .all(|(ordinal, operand)| match operand {
                            AppliedRequirementOperand::Const(integer) => integer
                                .to_u64()
                                .is_some_and(|value| row.constants.contains(&(ordinal, value))),
                            AppliedRequirementOperand::Callback(span) => {
                                row.callbacks.contains(&(ordinal, *span))
                            }
                        });
                    if !matches_operands {
                        continue;
                    }
                }
                let commitment = summary
                    .module()
                    .boundary_machine(row.boundary)
                    .and_then(|header| header.declaration.as_ref())
                    .map(|declaration| declaration.service_declaration)
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error("missing checked native declaration")
                                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                        ]
                    })?;
                if let Some(existing) = checked_commitment
                    && existing != commitment
                {
                    return Err(vec![
                        Diagnostic::error(
                            "Build native binding has competing exact boundary occurrences",
                        )
                        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                    ]);
                }
                if !boundaries.contains(&row.boundary) {
                    boundaries.push(row.boundary);
                }
                checked_commitment = Some(commitment);
            }
            if checked_commitment.is_none()
                && supply.selection.resolved.is_generic
                && let Some(requirement_identity) = supply
                    .selection
                    .resolved
                    .service
                    .identity(supply.selection.resolved.requirement.key())
            {
                for schema in &summary.module().interfaces.service_schemas {
                    let surface = &schema.surface;
                    if surface.methods.iter().any(|method| {
                        surface.identity_text(method.requirement_identity) == requirement_identity
                    }) {
                        let commitment = surface.declaration_commitment();
                        if let Some(existing) = checked_commitment
                            && existing != commitment
                        {
                            return Err(vec![
                                Diagnostic::error(
                                    "Build native binding has competing exact service declarations",
                                )
                                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                                .with_source_span(supply.selection.source_span),
                            ]);
                        }
                        checked_commitment = Some(commitment);
                    }
                }
            }
            let selection =
                native_supply_selection(&supply.selection, formations, checked_commitment)
                    .map_err(|reason| {
                        vec![
                            Diagnostic::error(reason)
                                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                                .with_source_span(supply.selection.source_span),
                        ]
                    })?;
            Ok(CompletedNativeSupply {
                boundaries,
                supply: provider_choice_inputs::NativeBuildSupply {
                    selection,
                    evaluation: Arc::clone(&supply.evaluation),
                },
            })
        })
        .collect()
}

pub(in super::super) fn materialize_target_native_bindings(
    module: &terminal_psi::TerminalModule,
    native_supplies: &[CompletedNativeSupply],
    target: &str,
) -> Result<Vec<build_model::receipts::NativeBindingMaterialization>, Vec<Diagnostic>> {
    let mut bindings = Vec::new();
    let mut emitted_boundaries: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        build_model::receipts::NativeBindingMaterialization,
    )> = Vec::new();
    for row in native_supplies
        .iter()
        .filter(|row| row.supply.selection.target.canonical_name() == target)
    {
        for &boundary in &row.boundaries {
            let label = module
                .boundary_machine(boundary)
                .and_then(|header| module.identities.text(header.identity))
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error("missing checked native requirement identity")
                            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                    ]
                })?;
            let mut binding = row.supply.materialization();
            binding.requirement_identity = Box::from(label);
            if let Some((_, previous)) = emitted_boundaries
                .iter()
                .find(|(existing, _)| *existing == boundary)
                && previous.target == binding.target
                && previous.locator == binding.locator
            {
                continue;
            }
            bindings.push(binding.clone());
            emitted_boundaries.push((boundary, binding));
        }
    }
    Ok(bindings)
}

pub(in super::super) fn native_supply_selection(
    selection: &SideTableNativeBindingSelection,
    formations: &[crate::declaration_selection::NativeBindingFormation],
    checked_commitment: Option<[u8; 32]>,
) -> Result<provider_choice_inputs::NativeBindingSelection, String> {
    use native_binding_declarations::NativeBindingOrigin;
    let supplier_package = selection
        .supplier_package
        .ok_or("native binding lost its supplying package")?;
    let service_declaration = selection.resolved.service.commitment();
    if checked_commitment.is_some_and(|commitment| commitment != service_declaration) {
        return Err(format!(
            "checked native service commitment changed for {} on {}",
            selection.resolved.identity(),
            selection.target.canonical_name()
        ));
    }
    let (source, requirement_identity) = match &selection.origin {
        NativeBindingOrigin::Captured {
            source,
            requirement_identity,
            service_declaration: commitment,
        } => {
            if *commitment != service_declaration {
                return Err("captured native service commitment changed".into());
            }
            (source.clone(), requirement_identity.to_string())
        }
        NativeBindingOrigin::Local { request, author } => {
            let mut matching = formations
                .iter()
                .filter(|formation| formation.author == *author && formation.request == *request);
            let (Some(formation), None) = (matching.next(), matching.next()) else {
                return Err("native binding needs one exact Build formation".into());
            };
            if checked_commitment.is_none() {
                return Err("native binding needs one checked service declaration".into());
            }
            (
                formation.seal(supplier_package)?,
                selection.resolved.identity().to_owned(),
            )
        }
    };
    if source.producer.package != supplier_package
        || source.source_occurrence_digest == [0; 32]
        || service_declaration == [0; 32]
        || requirement_identity.is_empty()
        || source.producer.callable_identity.is_empty()
        || source.producer.declaration_path.is_empty()
    {
        return Err(
            "native binding lost its checked declaration or Build source occurrence".into(),
        );
    }
    let subject = symbols::SymbolHandle::from_parts(selection.resolved.requirement.owner.raw(), 1);
    let requirement = symbols::SymbolHandle::from_parts(selection.resolved.member.raw(), 1);
    Ok(provider_choice_inputs::NativeBindingSelection {
        application: None,
        subject,
        requirement,
        requirement_identity: requirement_identity.into_boxed_str(),
        service_declaration,
        target: selection.target,
        locator: selection.locator.clone(),
        producer: source.producer,
        source_occurrence_digest: source.source_occurrence_digest,
        supplier_package,
        source_span: selection.source_span,
    })
}
