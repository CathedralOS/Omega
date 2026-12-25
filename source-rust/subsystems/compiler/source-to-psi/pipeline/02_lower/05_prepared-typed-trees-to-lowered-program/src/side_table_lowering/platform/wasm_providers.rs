// Resolve sealed WebAssembly members against their bundled declarations.
// Lower the bodyless implementation independently of the required header so
// Stage 06 can check both contracts before publishing the external supply.
use super::{
    Elaboration, PreparedProviderSelection, SideTableContext, native_services, provider_contract,
};
use crate::{Unserved, refuse};
use language_core::bundled_files::{BundledFile, core_revision};
use language_core::sealed_intrinsics::{SealedIntrinsic, SealedIntrinsicCatalog, WasmOperation};
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use syntax_trees::item::{ConformanceMember, Item};
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{NominalDeclarationIdentity, TerminalCallableEnvelope};

pub(super) struct Member {
    requirement: BoundaryMachineId,
    implementation: BoundaryMachineId,
    operation: WasmOperation,
    symbol: u32,
    selection: usize,
    method: usize,
    member: std::sync::Arc<str>,
}

pub(super) fn lower_members(
    context: &mut SideTableContext<'_>,
    entry: MachineId,
    selections: &[PreparedProviderSelection],
) -> Checked<Vec<Member>> {
    let mut rows: Vec<Member> = Vec::new();
    let Some(files) = context.sources else {
        return Ok(rows);
    };
    let syntax = context.syntax;
    let invalid = || {
        refuse(
            entry,
            Construct::Machine,
            Unserved::Declaration("sealed WebAssembly provider lost its matching Core declaration"),
        )
    };
    for (selection_index, selection) in selections.iter().enumerate() {
        if !selection.selected || !WasmOperation::is_wasm_target(&selection.target_name) {
            continue;
        }
        let Some(handle) = context.item_for_symbol(selection.conformance_symbol_id) else {
            continue;
        };
        let Item::Conformance(provider) = syntax.items.item(handle) else {
            continue;
        };
        if files.bundled_core_file(provider.trait_name.source_span().source_id)
            != Some(BundledFile::CoreWasmPrimitives)
        {
            continue;
        }
        for (method_index, method) in selection.methods.iter().enumerate() {
            let Some(required) = context
                .lowered_requirements
                .iter()
                .find(|row| row.requirement == method.requirement)
                .map(|row| row.boundary)
            else {
                continue;
            };
            let member_path = format!("{}::{}", selection.provider_name, method.requirement_name);
            let classify = |name| {
                SealedIntrinsicCatalog::classify_bundled(BundledFile::CoreWasmPrimitives, name)
            };
            let (
                Some(SealedIntrinsic::WasmRequirement(operation)),
                Some(SealedIntrinsic::WasmRealization(actual)),
            ) = (classify(&method.requirement_name), classify(&member_path))
            else {
                return Err(invalid());
            };
            let trait_handle = context
                .item_for_symbol(method.requirement.owner.raw())
                .ok_or_else(invalid)?;
            let Item::Trait(definition) = syntax.items.item(trait_handle) else {
                return Err(invalid());
            };
            if actual != operation
                || files.bundled_core_file(definition.name.source_span().source_id)
                    != Some(BundledFile::CoreWasmPrimitives)
            {
                return Err(invalid());
            }
            let (ordinal, machine) = syntax
                .items
                .conformance_members(provider.members)
                .iter()
                .enumerate()
                .find_map(|(ordinal, member)| {
                    let ConformanceMember::Machine(machine) = member else {
                        return None;
                    };
                    (machine.boundary && machine.name.as_str(syntax) == method.method_name.as_ref())
                        .then_some((ordinal, machine))
                })
                .ok_or_else(invalid)?;
            let symbol = context
                .resolved
                .conformance_member_symbol(selection.conformance_symbol_id, ordinal)
                .ok_or_else(invalid)?
                .raw();
            let implementation = if let Some(existing) =
                rows.iter().find(|row| row.symbol == symbol)
            {
                existing.implementation
            } else {
                let state = syntax
                    .items
                    .state_handles(machine.states)
                    .first()
                    .map(|&handle| syntax.items.state(handle));
                let signature = super::declarations::lower_machine_signature(
                    context,
                    super::declarations::MachineSignatureRequest::new(
                        entry, symbol, machine, state,
                    ),
                )?;
                let state = state.ok_or_else(invalid)?;
                let (parameters, result) =
                    native_services::declared_types(syntax, state.parameters, state.return_type)
                        .map_err(|_| invalid())?;
                let boundary = context.allocate_boundary(
                    &member_path,
                    signature,
                    crate::declare::boundary_sources::BoundaryOrigin::Authored(
                        machine.name.source_span(),
                    ),
                );
                let supplied = context
                    .boundaries
                    .rows
                    .get_mut(boundary)
                    .ok_or_else(invalid)?;
                if machine.terminates_guarantee {
                    supplied.envelope.termination =
                        terminal_psi::TerminalCallableTermination::Terminates {
                            premises: Vec::new(),
                        };
                }
                supplied
                    .declaration
                    .set_declared_types(parameters, result.unwrap_or_else(|| "unit".to_owned()));
                boundary
            };
            rows.push(Member {
                requirement: required,
                implementation,
                operation,
                symbol,
                selection: selection_index,
                method: method_index,
                member: std::sync::Arc::from(member_path),
            });
        }
    }
    Ok(rows)
}

pub(super) fn attach(
    elaboration: &mut Elaboration,
    selections: &[PreparedProviderSelection],
    rows: &[Member],
) -> Result<(), &'static str> {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, callable_declaration_path, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    use terminal_psi::{
        ExternalProviderConformance, ExternalProviderOwner, TerminalSealedNativeIntrinsic,
    };
    if rows.is_empty() {
        return Ok(());
    }
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let exact = |name: &str| {
        compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::ToolchainSource, &core_revision::WASM_PRIMITIVES),
                atom(Label::Path, name),
            ],
        )
    };
    for row in rows {
        let selection = &selections[row.selection];
        let method = &selection.methods[row.method];
        let schema = identities.intern(&format!("toolchain::{}", selection.schema_name));
        let provider = identities.intern(&exact(&selection.provider_name));
        let owner = identities.intern(&format!(
            "toolchain::conformance({})",
            selection.provider_name
        ));
        let service = elaboration
            .module
            .boundary_machine(row.requirement)
            .and_then(|boundary| boundary.owning_service)
            .and_then(|service| elaboration.module.service(service))
            .ok_or("missing WebAssembly service")?
            .identity;
        let choice = terminal_psi::TerminalProviderSelection {
            target: std::sync::Arc::clone(&selection.target_name),
            composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
            schema_declaration: schema,
            schema_application: service,
            provider_declaration: provider,
            provider_identity: owner,
            provider_application: None,
            provider_package: None,
            provider_custody:
                semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
        };
        if !elaboration
            .module
            .interfaces
            .provider_selections
            .contains(&choice)
        {
            elaboration
                .module
                .interfaces
                .provider_selections
                .push(choice);
        }
        if elaboration
            .external_provider_candidates
            .iter()
            .any(|candidate| {
                candidate.requirement == row.requirement
                    && candidate.native_boundary == Some(row.implementation)
            })
        {
            continue;
        }
        let mut bind = |id, machine: &str, state: &str, path: &str| {
            let boundary = elaboration
                .module
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|boundary| boundary.id == id)
                .ok_or("missing WebAssembly header")?;
            let declaration = boundary
                .declaration
                .as_mut()
                .ok_or("missing WebAssembly declaration")?;
            let callable = identities
                .text(boundary.identity)
                .ok_or("missing WebAssembly callable")?;
            let semantic = format!("toolchain::{}", callable_declaration_path(path, callable));
            declaration.source.semantic_declaration = identities.intern(&semantic);
            declaration.source.machine =
                NominalDeclarationIdentity::new(identities.intern(&exact(machine)));
            declaration.source.state =
                NominalDeclarationIdentity::new(identities.intern(&exact(state)));
            declaration.execution = terminal_psi::CheckedBoundaryExecution::Provider;
            boundary.owner = declaration.source.machine.clone();
            Ok::<_, &'static str>(declaration.source.clone())
        };
        let requirement = bind(
            row.requirement,
            &selection.schema_name,
            &method.requirement_name,
            &method.requirement_name,
        )?;
        let realization = bind(
            row.implementation,
            &row.member,
            &format!("{}::{}", row.member, method.method_name),
            &row.member,
        )?;
        let (required, _) = provider_contract(elaboration, row.requirement)?;
        let (supplied, _) = provider_contract(elaboration, row.implementation)?;
        let envelope = |id| -> Result<TerminalCallableEnvelope, _> {
            elaboration
                .module
                .execution
                .callables
                .boundary_envelope(id)
                .cloned()
                .ok_or("missing WebAssembly envelope")
        };

        let conformance = ExternalProviderConformance {
            requirement: requirement.machine,
            requirement_identity: requirement.callable,
            requirement_package: None,
            numeric_intrinsic: None,
            sealed_intrinsic: Some(TerminalSealedNativeIntrinsic::Wasm(row.operation)),
            requirement_schema: None,
            target: None,
            realization,
            realization_package: None,
            provider: Some(ExternalProviderOwner {
                declaration: NominalDeclarationIdentity::new(provider),
                identity: owner,
                package: None,
            }),
            binding: semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic,
        };
        let source = symbols::SymbolHandle::from_parts(row.symbol, 1);
        elaboration.external_provider_candidates.push(
            terminal_check_tables::contracts::ExternalProviderCandidate {
                source,
                state: source,
                requirement: row.requirement,
                required,
                supplied,
                required_envelope: envelope(row.requirement)?,
                supplied_envelope: envelope(row.implementation)?,
                conformance,
                completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                native_boundary: Some(row.implementation),
            },
        );
    }
    for choice in &elaboration.module.interfaces.provider_selections {
        if elaboration
            .module
            .interfaces
            .service_schemas
            .iter()
            .any(|schema| {
                schema.application == choice.schema_application
                    && schema.declaration == choice.schema_declaration
            })
        {
            continue;
        }
        let mut surface = service_surface::ServiceSurface::default();
        for row in rows {
            let selection = &selections[row.selection];
            if selection.target_name != choice.target
                || identities.text(choice.schema_declaration)
                    != Some(format!("toolchain::{}", selection.schema_name).as_str())
            {
                continue;
            }
            let method = &selection.methods[row.method];
            let boundary = elaboration
                .module
                .boundary_machine(row.requirement)
                .ok_or("missing Wasm boundary")?;
            let header = boundary.declaration.as_ref().ok_or("missing Wasm header")?;
            let callable = identities
                .text(boundary.identity)
                .ok_or("missing callable")?;
            surface.trait_name = surface.identities.intern(&selection.schema_name);
            let mut reach = boundary
                .published_service_ceiling
                .iter()
                .map(|&id| {
                    elaboration
                        .module
                        .service(id)
                        .and_then(|service| identities.text(service.identity))
                        .map(Box::<str>::from)
                        .ok_or("missing Wasm service reach")
                })
                .collect::<Result<Vec<_>, _>>()?;
            reach.sort_unstable();
            surface.methods.push(service_surface::ServiceMethod {
                name: Box::from(method.method_name.as_ref()),
                requirement_owner: Box::from(selection.schema_name.as_ref()),
                requirement_identity: surface.identities.intern(callable),
                parameter_count: method.parameter_types.len(),
                parameter_type_identities: method
                    .parameter_types
                    .iter()
                    .map(|name| surface.identities.intern(name))
                    .collect(),
                has_result: method.result_type.is_some(),
                result_type_identity: surface
                    .identities
                    .intern(method.result_type.as_deref().unwrap_or("unit")),
                declared_type_signature: service_surface::declared_type_signature(
                    method.parameter_types.iter().map(std::sync::Arc::as_ref),
                    method.result_type.as_deref().unwrap_or("unit"),
                )?,
                service_reach: reach,
                may_block: header.source.published_may_block,
                may_suspend: header.source.published_may_suspend,
                terminates_guarantee: boundary.unconditional_termination,
                completion: boundary.completion,
                ..Default::default()
            });
        }
        if !surface.methods.is_empty() {
            elaboration.module.interfaces.service_schemas.push(
                terminal_psi::TerminalServiceSchema {
                    declaration: choice.schema_declaration,
                    application: choice.schema_application,
                    surface: std::sync::Arc::new(native_services::complete_receiver(surface)?),
                },
            );
        }
    }
    elaboration
        .module
        .interfaces
        .service_schemas
        .sort_unstable_by_key(|schema| (schema.declaration, schema.application));
    elaboration.module.identities = identities.build();
    Ok(())
}
