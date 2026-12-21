// Support file for `logical_providers`: authenticates sealed fixed-image and
// Wasm external provider conformances against their revision-pinned Core
// catalog declarations.

use application_identity::type_identity::compiler_type_identity;
use application_identity::type_identity::encoding::{
    CoordinateTag, atom, bare, byte_atom, callable_declaration_path, compound,
};
use application_identity::type_identity::vocabulary::{Label, NameForm, OwnerForm};
use language_core::bundled_files::{BundledFile, core_revision};
use language_core::sealed_intrinsics::{
    FixedImageOperation, SealedIntrinsic, SealedIntrinsicCatalog, SealedProviderTargetClass,
    WasmOperation,
};
use semantic_vocabulary::{
    BoundaryRequirementKind, ExternalBindingIdentity, IntegerType, ScalarType,
};
use terminal_psi::{
    BoundaryMachineResult, ExternalProviderConformance, TerminalModule, TerminalProviderSelection,
    TerminalSealedNativeIntrinsic,
};

use super::text;

pub(super) fn selected<'m>(
    module: &'m TerminalModule,
    choice: &TerminalProviderSelection,
    requirement: &str,
) -> Result<Option<(usize, &'m ExternalProviderConformance)>, String> {
    let mut matched = None;
    for (position, supply) in module.interfaces.external_providers.iter().enumerate() {
        if supply.sealed_intrinsic.is_none() {
            continue;
        }
        let Some(owner) = &supply.provider else {
            continue;
        };
        if owner.declaration.identity() != choice.provider_declaration
            || owner.identity != choice.provider_identity
            || owner.package != choice.provider_package
            || text(module, supply.requirement_identity)? != requirement
        {
            continue;
        }
        supply.validate(&module.identities)?;
        if choice.provider_custody
            != semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain
            || choice.provider_application.is_some()
            || choice.composition_mode
                != semantic_vocabulary::source_selections::CompositionMode::Fused
        {
            return Err(
                "a sealed fixed-image supply requires its exact bundled implementation".into(),
            );
        }
        let Some(intrinsic) = supply.sealed_intrinsic else {
            continue;
        };
        let target_class = SealedProviderTargetClass::for_target_name(&choice.target);
        let supply_target_matches = if intrinsic.requires_pinned_supply_target() {
            supply.target.as_deref() == Some(choice.target.as_str())
        } else {
            supply.target.is_none()
        };
        let operation = match intrinsic {
            TerminalSealedNativeIntrinsic::FixedImage(operation) => {
                if !supply_target_matches || target_class != intrinsic.required_target_class() {
                    return Err(
                        "the selected fixed-image operation requires a fixed-image target".into(),
                    );
                }
                if matched.is_some() {
                    return Err(
                        "chosen provider has competing fixed-image conformances for the same requirement"
                            .into(),
                    );
                }
                verify_fixed_image_member(module, choice, supply, owner, operation)?;
                let _ = operation;
                matched = Some((position, supply));
                continue;
            }
            TerminalSealedNativeIntrinsic::Wasm(operation) => operation,
            // Hosted intrinsics are realized by the host runtime, not as
            // logical providers in this table, so fail closed here.
            TerminalSealedNativeIntrinsic::Hosted(_) => {
                return Err(
                    "selected external operation has no admitted logical provider realization"
                        .into(),
                );
            }
        };
        if !supply_target_matches || target_class != intrinsic.required_target_class() {
            return Err("the selected Wasm primitive requires a WebAssembly target".into());
        }
        if matched.is_some() {
            return Err(
                "chosen provider has competing Wasm conformances for the same requirement".into(),
            );
        }
        verify_wasm_member(module, choice, supply, owner, operation)?;
        matched = Some((position, supply));
    }
    Ok(matched)
}

// Pin every declaration, service, callable coordinate, and signature field
// against the exact bundled Core file revision so an untrusted artifact cannot
// spoof a sealed fixed-image intrinsic under a lookalike name.
fn verify_fixed_image_member(
    module: &TerminalModule,
    choice: &TerminalProviderSelection,
    supply: &ExternalProviderConformance,
    owner: &terminal_psi::ExternalProviderOwner,
    operation: FixedImageOperation,
) -> Result<(), String> {
    use crate::program_storage_entry::surface_parameter;
    let (source_file, revision) = match operation {
        FixedImageOperation::ProgramImageRetainedSuffixStart => {
            (BundledFile::CoreProgramImage, core_revision::PROGRAM_IMAGE)
        }
        FixedImageOperation::ProgramStorageEntry => {
            (BundledFile::CoreExtent, core_revision::EXTENT)
        }
    };
    let catalog_path = |intrinsic| {
        SealedIntrinsicCatalog::exact_declaration(intrinsic)
            .filter(|member| member.source == source_file)
            .map(|member| member.declaration)
            .ok_or("fixed-image operation lost its bundled declaration")
    };
    let method = catalog_path(SealedIntrinsic::FixedImageRequirement(operation))?;
    let member = catalog_path(SealedIntrinsic::FixedImageRealization(operation))?;
    let semantic_vocabulary::RequirementName {
        owner: service,
        method: name,
    } = semantic_vocabulary::RequirementName::parse(method)
        .ok_or("fixed-image requirement has no owner")?;
    let realization = semantic_vocabulary::RequirementName::parse(member)
        .ok_or("fixed-image realization has no provider")?;
    let implementation = semantic_vocabulary::RequirementName::parse(realization.owner)
        .ok_or("fixed-image realization has no provider")?;
    if realization.method != name || implementation.method != service {
        return Err("catalog realization does not implement its declared requirement".into());
    }
    let provider = implementation.owner;
    let leaf = &supply.realization;
    let boundary = unique_boundary_for_requirement(
        module,
        supply.requirement_identity,
        "fixed-image operation has no declared requirement",
        "fixed-image operation has competing declared requirements",
    )?;
    let checked = boundary
        .declaration
        .as_ref()
        .ok_or("fixed-image requirement has no checked source")?;
    let declared = &checked.source;

    if supply.binding != ExternalBindingIdentity::CompilerIntrinsic
        || supply.numeric_intrinsic.is_some()
        || supply.requirement_schema.is_some()
        || owner.package.is_some()
        || supply.realization_package.is_some()
        || supply.requirement_package.is_some()
        || declared.machine != supply.requirement
        || boundary.owner != supply.requirement
        || declared.callable != boundary.identity
        || checked.execution != terminal_psi::CheckedBoundaryExecution::Provider
        || !checked.method_arguments.is_empty()
        || declared.specialization.is_some()
        || declared.published_may_suspend
        || declared.published_may_block
        || !no_additional_obligations(boundary)
        || boundary.kind != BoundaryRequirementKind::Trait
        || boundary.role != terminal_psi::BoundaryDeclarationRole::Callable
        || boundary.completion != terminal_psi::BoundaryCompletion::NormalReturn
        || !boundary.scalar_parameters.is_empty()
        || leaf.parameter_types != declared.parameter_types
        || leaf.result_type != declared.result_type
        || leaf.specialization.is_some()
        || leaf.published_may_suspend
        || leaf.published_may_block
    {
        return Err(
            "fixed-image operation differs from its checked Core member or requirement".into(),
        );
    }

    let parameters = match operation {
        FixedImageOperation::ProgramImageRetainedSuffixStart => String::new(),
        FixedImageOperation::ProgramStorageEntry => {
            [surface_parameter(), surface_parameter()].join(",")
        }
    };
    let exact = |path| {
        compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::ToolchainSource, &revision),
                atom(Label::Path, path),
            ],
        )
    };
    let callable = |path| {
        compound(
            CoordinateTag::NamedCallable,
            [
                atom(
                    CoordinateTag::Path,
                    &compound(
                        NameForm::Nominal,
                        [bare(OwnerForm::Toolchain), atom(Label::Path, path)],
                    ),
                ),
                atom(CoordinateTag::Parameters, &parameters),
                atom(CoordinateTag::ResultDispatch, ""),
            ],
        )
    };
    let required_callable = callable(method);
    let supplied_callable = callable(member);

    if text(module, choice.schema_declaration)? != format!("toolchain::{service}")
        || !module.interfaces.services.iter().any(|row| {
            Some(row.id) == boundary.owning_service
                && row.identity == choice.schema_application
                && row.parents.is_empty()
        })
        || text(module, owner.identity)? != format!("toolchain::conformance({provider})")
        || text(module, owner.declaration.identity())? != exact(provider)
        || text(module, supply.requirement.identity())? != exact(service)
        || text(module, declared.state.identity())? != exact(method)
        || text(module, boundary.identity)? != required_callable
        || text(module, declared.semantic_declaration)?
            != format!(
                "toolchain::{}",
                callable_declaration_path(method, &required_callable)
            )
        || text(module, leaf.machine.identity())? != exact(member)
        || text(module, leaf.state.identity())? != exact(&format!("{member}::{name}"))
        || text(module, leaf.callable)? != supplied_callable
        || text(module, leaf.semantic_declaration)?
            != format!(
                "toolchain::{}",
                callable_declaration_path(member, &supplied_callable)
            )
    {
        return Err(
            "fixed-image operation differs from its checked Core member or requirement".into(),
        );
    }
    let matches = match operation {
        FixedImageOperation::ProgramImageRetainedSuffixStart => {
            let address =
                IntegerType::address(64).map_err(|_| "invalid fixed-image address type")?;
            declared.parameter_types.is_empty()
                && boundary.parameter_order.is_empty()
                && boundary.structural_parameters.is_empty()
                && boundary.requires.is_empty()
                && boundary.scalar_requires.is_empty()
                && boundary.crash_routes.is_empty()
                && boundary.result
                    == BoundaryMachineResult::Scalar(ScalarType::Integer(address).into())
                && text(module, declared.result_type)? == compiler_type_identity("address")
        }
        FixedImageOperation::ProgramStorageEntry => storage_transport(module, boundary, declared)?,
    };
    if !matches {
        return Err(
            "fixed-image operation differs from its checked Core member or requirement".into(),
        );
    }
    Ok(())
}

// Neither an address observation nor an ordinary storage transfer can issue roots.
fn no_additional_obligations(boundary: &terminal_psi::BoundaryMachineDeclaration) -> bool {
    boundary.unconditional_termination
        && boundary.numeric_intrinsic.is_none()
        && boundary.attachment.is_none()
        && boundary.result_lifetimes.as_deref() == Some(&[])
        && boundary.result_reference_regions.is_empty()
        && boundary.scalar_ensures.is_empty()
        && boundary.normal_qualifications.is_empty()
        && boundary.scalar_domain_requirements.is_empty()
        && boundary.membership_requires.is_empty()
        && boundary.membership_ensures.is_empty()
        && boundary.reference_outputs.is_empty()
        && boundary.content_guarantees.is_empty()
        && boundary.program_local_root_introductions.is_empty()
        && boundary.fixed_service_reach.is_empty()
        && boundary.published_service_ceiling.is_empty()
        && boundary.published_synchronous_entries.is_empty()
        && !boundary.service_reach_is_installation_bound
}

// `ProgramStorageEntry` transfers between two distinct structural places
// (image and storage) that both satisfy `ProgramStorageGrant` with no-wrap
// preconditions and unconditional Trap/Abort crash routes.
fn storage_transport(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    declared: &terminal_psi::CheckedMachineDeclaration,
) -> Result<bool, String> {
    use terminal_psi::{
        BoundaryParameterKind, CrashCause, CrashRouteGuard, StructuralDomainRequirement,
    };
    let grant =
        crate::program_storage_entry::ProgramStorageGrant::from_module(module, boundary.identity)?;
    let [image, storage] = boundary.structural_parameters.as_slice() else {
        return Ok(false);
    };
    let crashes = [CrashCause::Trap, CrashCause::Abort].iter().all(|cause| {
        boundary
            .crash_routes
            .iter()
            .any(|route| route.cause == *cause && route.alternatives == [CrashRouteGuard::Truth])
    });
    Ok(image.place != storage.place
        && grant.accepts(0, image)
        && grant.accepts(1, storage)
        && declared.parameter_types == [grant.declared_type; 2]
        && boundary.parameter_order == [BoundaryParameterKind::Structural; 2]
        && boundary.scalar_requires == [grant.no_wrap(image.place), grant.no_wrap(storage.place)]
        && boundary
            .requires
            .iter()
            .cloned()
            .eq(StructuralDomainRequirement::declared_roots(
                &boundary.structural_parameters,
            ))
        && boundary.crash_routes.len() == 2
        && crashes
        && boundary.result == BoundaryMachineResult::Unit
        && text(module, declared.result_type)? == "unit")
}

// Same revision-pinned Core catalog check as `verify_fixed_image_member`,
// specialized to `CoreWasmPrimitives` signatures and blocking flags.
fn verify_wasm_member(
    module: &TerminalModule,
    choice: &TerminalProviderSelection,
    supply: &ExternalProviderConformance,
    owner: &terminal_psi::ExternalProviderOwner,
    operation: WasmOperation,
) -> Result<(), String> {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    let catalog_path = |intrinsic| {
        SealedIntrinsicCatalog::exact_declaration(intrinsic)
            .filter(|member| member.source == BundledFile::CoreWasmPrimitives)
            .map(|member| member.declaration)
            .ok_or("Wasm primitive lost its bundled declaration")
    };
    let method = catalog_path(SealedIntrinsic::WasmRequirement(operation))?;
    let member = catalog_path(SealedIntrinsic::WasmRealization(operation))?;
    let semantic_vocabulary::RequirementName {
        owner: service,
        method: name,
    } = semantic_vocabulary::RequirementName::parse(method)
        .ok_or("Wasm requirement has no owner")?;
    let realization = semantic_vocabulary::RequirementName::parse(member)
        .ok_or("Wasm realization has no provider")?;
    let implementation = semantic_vocabulary::RequirementName::parse(realization.owner)
        .ok_or("Wasm realization has no provider")?;
    if realization.method != name || implementation.method != service {
        return Err("catalog realization does not implement its declared requirement".into());
    }
    let provider = implementation.owner;
    let exact = |path| {
        compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::ToolchainSource, &core_revision::WASM_PRIMITIVES),
                atom(Label::Path, path),
            ],
        )
    };
    let leaf = &supply.realization;
    let boundary = unique_boundary_for_requirement(
        module,
        supply.requirement_identity,
        "Wasm primitive has no declared requirement",
        "Wasm primitive has competing declared requirements",
    )?;
    let checked = boundary
        .declaration
        .as_ref()
        .ok_or("Wasm requirement has no checked source")?;
    let declared = &checked.source;
    let boundary_callable = text(module, boundary.identity)?;
    let leaf_callable = text(module, leaf.callable)?;
    let i32_scalar = || -> Result<ScalarType, String> {
        Ok(ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, 32).map_err(|_| "invalid i32")?,
        ))
    };
    let u32_scalar = || -> Result<ScalarType, String> {
        Ok(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).map_err(|_| "invalid u32")?,
        ))
    };
    let i64_scalar = || -> Result<ScalarType, String> {
        Ok(ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, 64).map_err(|_| "invalid i64")?,
        ))
    };
    let u64_scalar = || -> Result<ScalarType, String> {
        Ok(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| "invalid u64")?,
        ))
    };
    let signature_ok = match operation {
        WasmOperation::MemoryGrow => {
            boundary.structural_parameters.is_empty()
                && boundary.scalar_parameters.len() == 1
                && boundary.scalar_parameters[0] == u64_scalar()?
                && boundary.result == BoundaryMachineResult::Scalar(i64_scalar()?.into())
                && !declared.published_may_block
        }
        WasmOperation::AtomicWait32 => {
            boundary.structural_parameters.len() == 1
                && boundary.scalar_parameters.len() == 2
                && boundary.scalar_parameters[0] == u32_scalar()?
                && boundary.scalar_parameters[1] == i64_scalar()?
                && boundary.result == BoundaryMachineResult::Scalar(i32_scalar()?.into())
                && declared.published_may_block
        }
        WasmOperation::AtomicWait64 | WasmOperation::AtomicCellWait64 => {
            boundary.structural_parameters.len() == 1
                && boundary.scalar_parameters.len() == 2
                && boundary.scalar_parameters[0] == u64_scalar()?
                && boundary.scalar_parameters[1] == i64_scalar()?
                && boundary.result == BoundaryMachineResult::Scalar(i32_scalar()?.into())
                && declared.published_may_block
        }
        WasmOperation::AtomicNotify | WasmOperation::AtomicCellNotify => {
            boundary.structural_parameters.len() == 1
                && boundary.scalar_parameters.len() == 1
                && boundary.scalar_parameters[0] == u32_scalar()?
                && boundary.result == BoundaryMachineResult::Scalar(i32_scalar()?.into())
                && !declared.published_may_block
        }
    };

    if supply.binding != ExternalBindingIdentity::CompilerIntrinsic
        || supply.numeric_intrinsic.is_some()
        || supply.requirement_schema.is_some()
        || owner.package.is_some()
        || supply.realization_package.is_some()
        || supply.requirement_package.is_some()
        || declared.machine != supply.requirement
        || boundary.owner != supply.requirement
        || declared.callable != boundary.identity
        || checked.execution != terminal_psi::CheckedBoundaryExecution::Provider
        || !checked.method_arguments.is_empty()
        || declared.specialization.is_some()
        || declared.published_may_suspend
        || boundary.kind != BoundaryRequirementKind::Trait
        || boundary.role != terminal_psi::BoundaryDeclarationRole::Callable
        || boundary.completion != terminal_psi::BoundaryCompletion::NormalReturn
        || leaf.parameter_types != declared.parameter_types
        || leaf.result_type != declared.result_type
        || leaf.specialization.is_some()
        || leaf.published_may_suspend
        || leaf.published_may_block != declared.published_may_block
        || !signature_ok
        || text(module, choice.schema_declaration)? != format!("toolchain::{service}")
        || !module.interfaces.services.iter().any(|row| {
            Some(row.id) == boundary.owning_service
                && row.identity == choice.schema_application
                && row.parents.is_empty()
        })
        || text(module, owner.identity)? != format!("toolchain::conformance({provider})")
        || text(module, owner.declaration.identity())? != exact(provider)
        || text(module, supply.requirement.identity())? != exact(service)
        || text(module, declared.state.identity())? != exact(method)
        || text(module, declared.semantic_declaration)?
            != format!(
                "toolchain::{}",
                callable_declaration_path(method, boundary_callable)
            )
        || text(module, leaf.machine.identity())? != exact(member)
        || text(module, leaf.state.identity())? != exact(&format!("{member}::{name}"))
        || text(module, leaf.semantic_declaration)?
            != format!(
                "toolchain::{}",
                callable_declaration_path(member, leaf_callable)
            )
    {
        return Err("Wasm primitive differs from its checked Core member or requirement".into());
    }
    Ok(())
}

fn unique_boundary_for_requirement<'m>(
    module: &'m TerminalModule,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
    missing: &'static str,
    duplicate: &'static str,
) -> Result<&'m terminal_psi::BoundaryMachineDeclaration, String> {
    let mut matches = module
        .interfaces
        .boundary_machines
        .iter()
        .filter(|row| row.identity == requirement_identity);
    let boundary = matches.next().ok_or(missing)?;
    if matches.next().is_some() {
        return Err(duplicate.into());
    }
    Ok(boundary)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BoundaryCompletion, BoundaryMachineId, MachineId};
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, NominalDeclarationIdentity,
        TerminalIdentityIndex,
    };

    fn boundary_row(id: u64, identity: TerminalIdentityIndex) -> BoundaryMachineDeclaration {
        BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(id).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Trait,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            identity,
            owner: NominalDeclarationIdentity::new(identity),
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Unit,
            result_reference_regions: Vec::new(),
            result_lifetimes: Some(Vec::new()),
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    }

    #[test]
    fn unique_boundary_for_requirement_rejects_missing_and_duplicate_rows() {
        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        let req = TerminalIdentityIndex(7);
        let other = TerminalIdentityIndex(8);

        assert_eq!(
            unique_boundary_for_requirement(&module, req, "missing", "duplicate").unwrap_err(),
            "missing"
        );

        module
            .interfaces
            .boundary_machines
            .push(boundary_row(1, req));
        module
            .interfaces
            .boundary_machines
            .push(boundary_row(2, other));
        assert_eq!(
            unique_boundary_for_requirement(&module, req, "missing", "duplicate")
                .unwrap()
                .id,
            BoundaryMachineId::new(1).unwrap()
        );

        module
            .interfaces
            .boundary_machines
            .push(boundary_row(3, req));
        assert_eq!(
            unique_boundary_for_requirement(&module, req, "missing", "duplicate").unwrap_err(),
            "duplicate"
        );
    }
}
