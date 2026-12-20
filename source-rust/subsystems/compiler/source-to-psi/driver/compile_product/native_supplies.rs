use super::{
    Arc, CompletedNativeSupply, Diagnostic, DriverRefusalKind, LoweredExport, LoweredRequirement,
    SideTableNativeBindingSelection, SideTableNativeBuildSupply, native_binding_declarations,
};

// Both a named function export and a callback address in exported data
// enter Omega without a caller that can receive an unwinding crash.
pub(super) fn validate_foreign_crash_routes(
    module: &terminal_psi::Psi,
    exports: &[LoweredExport],
    data: &[checked_program_to_psi::ExportedDataObject],
) -> Result<(), Vec<Diagnostic>> {
    let functions = exports
        .iter()
        .map(|export| (export.machine, &export.declaration_path));
    let callbacks = data.iter().flat_map(|object| {
        object
            .relocations
            .iter()
            .map(|relocation| (relocation.target_machine, &object.declaration_path))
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
    }
    Ok(())
}

pub(super) fn complete_native_supplies(
    supplies: &[SideTableNativeBuildSupply],
    default_body_native_bindings: &[(
        prepared_typed_trees_to_lowered_program::side_table_lowering::BoundaryRequirement,
        String,
        source_text::SourceSpan,
    )],
    lowered_requirements: &[LoweredRequirement],
    registrar_callback_spans: &[(
        semantic_vocabulary::BoundaryMachineId,
        u32,
        source_text::SourceSpan,
    )],
    summary: &checked_program_to_psi::AcceptedTerminalSummary,
    formations: &[crate::declaration_selection::NativeBindingFormation],
) -> Result<Vec<CompletedNativeSupply>, Vec<Diagnostic>> {
    use native_binding_declarations::AppliedRequirementOperand;
    for (requirement, identity, source_span) in default_body_native_bindings {
        if lowered_requirements
            .iter()
            .any(|row| row.requirement == *requirement)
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
                .filter(|row| row.requirement == supply.selection.resolved.requirement)
            {
                if !supply.selection.resolved.applied_operands.is_empty() {
                    let module = summary.module();
                    let matches_operands = supply
                        .selection
                        .resolved
                        .applied_operands
                        .iter()
                        .enumerate()
                        .all(|(index, operand)| match operand {
                            AppliedRequirementOperand::Const(expected_atom) => module
                                .boundary_machine(row.boundary)
                                .and_then(|header| header.declaration.as_ref())
                                .and_then(|declaration| declaration.method_arguments.get(index))
                                .is_some_and(|argument| match argument {
                                    terminal_psi::ClosedReachArgument::Const(id) => {
                                        let bare = expected_atom
                                            .strip_prefix("index-expression(")
                                            .and_then(|rest| rest.strip_suffix(')'))
                                            .unwrap_or(expected_atom.as_str());
                                        module.identities.text(*id).is_some_and(|text| {
                                            text == expected_atom.as_str() || text == bare
                                        })
                                    }
                                    terminal_psi::ClosedReachArgument::Type(_)
                                    | terminal_psi::ClosedReachArgument::Proposition(_)
                                    | terminal_psi::ClosedReachArgument::Machine { .. }
                                    | terminal_psi::ClosedReachArgument::Conformance { .. } => {
                                        false
                                    }
                                }),
                            AppliedRequirementOperand::Callback(expected_span) => {
                                u32::try_from(index).ok().is_some_and(|ordinal| {
                                    registrar_callback_spans.iter().any(
                                        |&(boundary, cb_ordinal, span)| {
                                            boundary == row.boundary
                                                && cb_ordinal == ordinal
                                                && span == *expected_span
                                        },
                                    )
                                })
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
                    .identity(supply.selection.resolved.requirement)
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

pub(super) fn materialize_target_native_bindings(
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
            binding.requirement_identity = label.to_owned();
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

pub(super) fn native_supply_selection(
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
            (source.clone(), requirement_identity.clone())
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
        requirement_identity,
        service_declaration,
        target: selection.target,
        locator: selection.locator.clone(),
        producer: source.producer,
        source_occurrence_digest: source.source_occurrence_digest,
        supplier_package,
        source_span: selection.source_span,
    })
}
