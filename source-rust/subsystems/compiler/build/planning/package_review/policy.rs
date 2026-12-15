//! Assemble a policy only after every inventory it claims is accounted for.
//! Empty rows below are justified by the accepted source/module inventories;
//! an unsupported nonempty inventory refuses before a baseline is returned.

use super::declarations::unavailable;
use super::input::PolicySource;
use super::provider_rows;
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackagePolicyBaseline, PackagePolicyBoundaryApplications, PackagePolicyCallables,
    PackagePolicyPublicApi, PackagePolicyRepresentation, PackagePolicyRestrictedBuildRequest,
    PackagePolicySelectedProviders, PackageReviewNominalIdentity,
    PackageReviewRepresentationArchitecture, PackageReviewRepresentationObjectFormat,
    PackageReviewRepresentationTarget, PackageReviewRepresentationTargetProfile,
    PackageReviewServiceIdentity,
};
use semantic_vocabulary::PackageKeyIdentity;
use target::TargetProfile;

pub(super) fn project(
    services: &[super::services::ReviewedService],
    input: &PolicySource<'_>,
    checked: &compiler::SelectedProviderResult,
    target: TargetProfile,
    package: PackageKeyIdentity,
    component_assumptions: Vec<review_evidence::record::PackagePolicyComponentAssumption>,
    unsafe_services: &[semantic_vocabulary::ServiceId],
) -> Result<PackagePolicyBaseline, Vec<Diagnostic>> {
    if input.sources().package_identity() != Some(package)
        || input.declarations.published_program() != checked.original_program()
        || checked.target_profile() != Some(target)
        || checked.native_target() != Some(target.native_target())
    {
        return Err(unavailable(
            "a policy for a different package or target activation",
        ));
    }
    let accepted = input.accepted();
    let choices = provider_rows::from_review(checked)?;
    let census =
        super::providers::AcceptedDeclarations::new(accepted, services, !choices.is_empty());
    let native = super::native_bindings::prepare(input, checked, package, target, &census)?;
    let providers = input.providers(
        checked,
        package,
        target,
        &census,
        native.declared(),
        choices,
    )?;
    let opaque_declarations = check_declaration_inventory(input, package, &providers.slots)?;
    let producer_availability = input.opaque_producer_availability(package)?;
    let selected_opaque = input.opaque_selected_availability(package)?;
    let source = declaration_policy(
        input,
        target,
        package,
        services,
        input.public_traits(package)?,
        &providers.bodies,
    )?;
    providers.validate_service_inventory(
        &census,
        &source.callables,
        &source.public_api.traits,
        unsafe_services,
    )?;
    let native_bindings = native.finish(checked, target, &selected_opaque)?;
    let mut public_api = source.public_api;
    public_api.traits.extend(providers.public_traits);
    if public_api.traits.len() > 1 {
        public_api
            .traits
            .sort_by(|left, right| left.identity.cmp(&right.identity));
    }
    let mut callables = source.callables;
    callables.extend(input.build_callables(package)?);
    callables.extend(providers.callables);
    if callables.len() > 1 {
        callables.sort_by(|left, right| left.identity.cmp(&right.identity));
    }
    input.populate_domain_uses(package, &mut public_api.domains, &callables)?;
    let terminal_permissions =
        super::terminal_permissions::project(input, checked, target, package, &selected_opaque)?;
    let representation_demands = super::representations::collect_demands(
        native_bindings
            .iter()
            .flat_map(|binding| &binding.method.calling)
            .chain(
                providers
                    .plans
                    .iter()
                    .flat_map(|plan| &plan.methods)
                    .flat_map(|method| &method.calling),
            )
            .chain(
                terminal_permissions
                    .services
                    .iter()
                    .flat_map(|service| &service.methods)
                    .flat_map(|method| &method.calling),
            ),
    );
    let selected_availability = selected_opaque
        .into_iter()
        .map(|record| record.selection)
        .collect();
    let mut semantic_dependencies = providers.semantic_dependencies;
    semantic_dependencies.extend(input.carried_dependencies(package)?);
    if semantic_dependencies.len() > 1 {
        semantic_dependencies.sort_unstable();
        semantic_dependencies.dedup();
    }
    let mut policy = PackagePolicyBaseline {
        schema_version: review_evidence::encoding::PACKAGE_POLICY_BASELINE_VERSION,
        package,
        target,
        public_api,
        callables: PackagePolicyCallables {
            package,
            target,
            callables,
        },
        selected_providers: PackagePolicySelectedProviders {
            package,
            target,
            plans: providers.plans,
            families: Vec::new(),
        },
        terminal_permissions,
        representation: PackagePolicyRepresentation {
            package,
            target: source.representation,
            declarations: opaque_declarations,
            producer_availability,
            selected_availability,
            demands: representation_demands,
        },
        native_bindings,
        external_supplies: Vec::new(),
        dangerous_capabilities: Vec::new(),
        slack_uses: Vec::new(),
        semantic_dependencies,
        boundary_applications: PackagePolicyBoundaryApplications {
            demands: Vec::new(),
            realizations: providers.applications,
        },
        service_audits: Vec::new(),
        restricted_build_requests: source.restricted_build_requests,
        component_assumptions,
    };
    let classes = super::authority::critical_services(input, checked, &policy)?;
    policy.apply_service_classes(&classes);
    policy.apply_service_audit_policy(&source.audits);
    policy.validate_canonical_structure().map_err(unavailable)?;
    Ok(policy)
}

struct PolicyDeclarations {
    public_api: PackagePolicyPublicApi,
    callables: Vec<review_evidence::record::PackagePolicyCallable>,
    representation: PackageReviewRepresentationTarget,
    restricted_build_requests: Vec<PackagePolicyRestrictedBuildRequest>,
    audits: Vec<PackageReviewServiceIdentity>,
}

fn declaration_policy(
    declarations: &PolicySource<'_>,
    target: TargetProfile,
    package: PackageKeyIdentity,
    services: &[super::services::ReviewedService],
    ordinary_traits: Vec<review_evidence::record::PackagePolicyTraitShape>,
    provider_bodies: &[semantic_vocabulary::MachineId],
) -> Result<PolicyDeclarations, Vec<Diagnostic>> {
    // The owned declaration census above refuses unserved admission claims,
    // including unused private claims. The provider inventory's separate
    // root-grant census also contains unrelated imported toolchain claims;
    // it cannot substitute for this package's own review subject.
    let config = &declarations.build().config;
    if !config.default_provider_selections.is_empty()
        || !config.wire_compatibility_demands.is_empty()
        || !config.grants.is_empty()
        || !config.behavior_exclusions.is_empty()
    {
        return Err(unavailable(
            "selected provider, representation or authority contracts",
        ));
    }
    let module = declarations.accepted().module();
    // Stage 05 publishes toolchain sealed fixed-image realizations whenever a
    // checked body demands their boundary trait (such as `ProgramImage` inside
    // an unselected UEFI adapter). Those compiler intrinsics belong to the
    // toolchain rather than this package's `external_supplies`; package-owned
    // or non-intrinsic external providers still refuse until retained.
    if !module.interfaces.provider_instance_requirements.is_empty()
        || !module.interfaces.boundary_application_candidates.is_empty()
        || !module.interfaces.boundary_application_demands.is_empty()
        || !module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
        || module
            .interfaces
            .external_providers
            .iter()
            .any(|provider| !is_unowned_toolchain_sealed_intrinsic(provider))
        || module
            .interfaces
            .callback_applications
            .iter()
            .any(|callback| !is_retained_native_callback_application(module, callback))
    {
        return Err(unavailable(
            "the accepted module's boundary and physical authority inventory",
        ));
    }
    let public_api = PackagePolicyPublicApi {
        traits: ordinary_traits,
        conformances: declarations.public_conformances(package)?,
        domains: declarations.public_domains(package)?,
        propositions: Vec::new(),
        mathematical_definitions: declarations.public_mathematical_definitions(package)?,
        consts: declarations.public_consts(package)?,
        operators: Vec::new(),
        data: declarations.public_data(package)?,
        type_aliases: declarations.public_type_aliases(package)?,
    };
    let callables = declarations.callables(package, services, provider_bodies)?;
    let representation = representation_target(target)?;
    let restricted_build_requests = declarations
        .restricted_build_requests
        .iter()
        .map(PackagePolicyRestrictedBuildRequest::from)
        .collect();
    let audits = declarations
        .declarations
        .service_audits()
        .iter()
        .map(|symbol| declarations.unapplied_service(*symbol))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(PolicyDeclarations {
        public_api,
        callables,
        representation,
        restricted_build_requests,
        audits,
    })
}

fn is_unowned_toolchain_sealed_intrinsic(
    provider: &terminal_psi::ExternalProviderConformance,
) -> bool {
    provider.sealed_intrinsic.is_some()
        && provider.binding == semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic
        && provider.requirement_package.is_none()
        && provider.realization_package.is_none()
        && provider
            .provider
            .as_ref()
            .is_some_and(|owner| owner.package.is_none())
}

fn check_declaration_inventory(
    declarations: &PolicySource<'_>,
    package: PackageKeyIdentity,
    reviewed_boundary_slots: &[symbols::SymbolHandle],
) -> Result<Vec<PackageReviewNominalIdentity>, Vec<Diagnostic>> {
    let typed = declarations.typed();
    let in_scope = |symbol, purpose| {
        source_compiler::representations::source_state::source_subjects::contains(
            typed,
            symbol,
            &[Some(package)],
            purpose,
        )
        .map_err(unavailable)
    };
    let owned = |symbol| {
        if in_scope(symbol, source_provenance::DependencyScope::Product)? {
            return Ok(true);
        }
        in_scope(symbol, source_provenance::DependencyScope::Build)
    };
    let mut opaque_declarations = Vec::new();
    for declaration in typed.data_definitions() {
        let mut build_owned = None;
        if declaration.supply_mode == language_core::DataSupplyMode::BoundaryOpaque {
            let in_product = in_scope(
                declaration.symbol,
                source_provenance::DependencyScope::Product,
            )?;
            let in_build = if in_product {
                false
            } else {
                *build_owned.insert(in_scope(
                    declaration.symbol,
                    source_provenance::DependencyScope::Build,
                )?)
            };
            if in_product || in_build {
                opaque_declarations.push(declarations.nominal(declaration.symbol)?);
            }
        }
        if declaration.is_public {
            let in_build = match build_owned {
                Some(result) => result,
                None => in_scope(
                    declaration.symbol,
                    source_provenance::DependencyScope::Build,
                )?,
            };
            if in_build {
                return Err(unavailable("Build-scope public data declarations"));
            }
        }
    }
    for declaration in typed
        .domain_definitions()
        .iter()
        .filter(|row| row.is_public)
    {
        if in_scope(
            declaration.symbol,
            source_provenance::DependencyScope::Build,
        )? {
            return Err(unavailable("Build-scope public domain declarations"));
        }
    }
    for declaration in typed.traits() {
        if declaration.is_boundary
            && !contains_sorted_symbol_key(reviewed_boundary_slots, declaration.symbol)
            && owned(declaration.symbol)?
        {
            return Err(unavailable("trait and boundary declaration contracts"));
        }
    }
    for declaration in typed.propositions().iter().filter(|row| {
        row.is_public
            || matches!(
                row.body,
                source_compiler::representations::source_state::proposition::PropositionBody::Primitive
            )
    }) {
        if owned(declaration.symbol)? {
            return Err(unavailable("public proposition contracts"));
        }
    }
    for declaration in typed.mathematical_definitions().iter() {
        use source_compiler::representations::source_state::mathematical::MathematicalBody;
        if matches!(declaration.body, MathematicalBody::Assumption) && owned(declaration.symbol)? {
            return Err(unavailable("mathematical assumptions"));
        }
        if declaration.is_public
            && declaration.application.is_none()
            && !declarations.owns(declaration.symbol, package)?
            && in_scope(
                declaration.symbol,
                source_provenance::DependencyScope::Build,
            )?
        {
            return Err(unavailable("Build-scope public mathematical definitions"));
        }
    }
    for declaration in typed.all_operators().filter(|row| row.is_public) {
        if owned(declaration.symbol)? {
            return Err(unavailable("public operator contracts"));
        }
    }
    for declaration in typed.wire_schemas().iter().filter(|row| row.is_public) {
        if owned(declaration.symbol)? {
            return Err(unavailable("public wire-schema contracts"));
        }
    }
    if opaque_declarations.len() > 1 {
        opaque_declarations.sort();
    }
    Ok(opaque_declarations)
}

pub(super) fn representation_target(
    target: TargetProfile,
) -> Result<PackageReviewRepresentationTarget, Vec<Diagnostic>> {
    use PackageReviewRepresentationTargetProfile as Profile;
    let profile = match target {
        TargetProfile::LinuxArm64 => Profile::LinuxArm64,
        TargetProfile::LinuxX64 => Profile::LinuxX64,
        TargetProfile::MacosArm64 => Profile::MacosArm64,
        TargetProfile::MacosX64 => Profile::MacosX64,
        TargetProfile::WindowsX64 => Profile::WindowsX64,
        TargetProfile::WindowsArm64 => Profile::WindowsArm64,
        TargetProfile::UefiX64 => Profile::UefiX64,
        TargetProfile::CrossPlatformCli => Profile::CrossPlatformCli,
        TargetProfile::LocalUnchecked => Profile::LocalUnchecked,
        TargetProfile::Wasm32Wasi => Profile::Wasm32Wasi,
        TargetProfile::Wasm32Freestanding => Profile::Wasm32Freestanding,
        TargetProfile::Wasm32WasiP2 => Profile::Wasm32WasiP2,
        TargetProfile::Wasm64Wasi => Profile::Wasm64Wasi,
        TargetProfile::Wasm64Freestanding => Profile::Wasm64Freestanding,
        TargetProfile::AlphaBootstrap => Profile::AlphaBootstrap,
    };
    let native = target.native_target();
    Ok(PackageReviewRepresentationTarget {
        profile,
        architecture: match native.architecture {
            target::Architecture::Aarch64 => PackageReviewRepresentationArchitecture::Aarch64,
            target::Architecture::X86_64 => PackageReviewRepresentationArchitecture::X86_64,
            target::Architecture::Wasm32 => PackageReviewRepresentationArchitecture::Wasm32,
            target::Architecture::Wasm64 => PackageReviewRepresentationArchitecture::Wasm64,
            target::Architecture::Alpha => PackageReviewRepresentationArchitecture::Alpha,
        },
        object_format: match native.object_format {
            target::ObjectFormat::Elf => PackageReviewRepresentationObjectFormat::Elf,
            target::ObjectFormat::MachO => PackageReviewRepresentationObjectFormat::MachO,
            target::ObjectFormat::Coff => PackageReviewRepresentationObjectFormat::Coff,
            target::ObjectFormat::WasmModule => PackageReviewRepresentationObjectFormat::WasmModule,
            target::ObjectFormat::WasmComponent => {
                PackageReviewRepresentationObjectFormat::WasmComponent
            }
            target::ObjectFormat::AlphaTape => PackageReviewRepresentationObjectFormat::AlphaTape,
        },
        pointer_size: u16::try_from(native.pointer_size)
            .map_err(|_| unavailable("target pointer size"))?,
        pointer_alignment: u16::try_from(native.pointer_alignment)
            .map_err(|_| unavailable("target pointer alignment"))?,
    })
}

/// A native callback application emitted for a `BoundaryCall` to a boundary
/// requirement with `native callback` parameters is already retained by the
/// reviewed boundary callable (`native_callback_parameters` + `Nominal`
/// static binder) and the reviewed inbound callback body. Unadmitted or
/// interrupt-owned callback applications stay refused.
fn is_retained_native_callback_application(
    module: &terminal_psi::TerminalModule,
    callback: &terminal_psi::TerminalCallbackApplication,
) -> bool {
    if !callback.entry_admitted {
        return false;
    }
    let Some(inbound_boundary) = callback.boundary else {
        return false;
    };
    if module.boundary_machine(inbound_boundary).is_none() {
        return false;
    }
    let Some(registrar_machine) = module.machine(callback.registrar_machine) else {
        return false;
    };
    registrar_machine.operations().any(|operation| {
        operation.id == callback.registrar
            && matches!(
                operation.kind,
                terminal_psi::OperationKind::BoundaryCall { boundary, .. }
                    if module.boundary_machine(boundary).is_some()
            )
    })
}

fn contains_sorted_symbol_key(
    sorted_symbols: &[symbols::SymbolHandle],
    target: symbols::SymbolHandle,
) -> bool {
    let Some(&first) = sorted_symbols.first() else {
        return false;
    };
    let target_key = super::providers::symbol_key(target);
    match super::providers::symbol_key(first).cmp(&target_key) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = sorted_symbols.len() - 1;
    if last_index == 0 {
        return false;
    }
    match super::providers::symbol_key(sorted_symbols[last_index]).cmp(&target_key) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return false;
    }
    sorted_symbols[1..last_index]
        .binary_search_by_key(&target_key, |symbol| super::providers::symbol_key(*symbol))
        .is_ok()
}

#[cfg(test)]
mod tests {
    use super::is_unowned_toolchain_sealed_intrinsic;
    use language_core::sealed_intrinsics::FixedImageOperation;
    use semantic_vocabulary::{ExternalBindingIdentity, PackageKeyIdentity};
    use terminal_psi::{
        CheckedMachineDeclaration, ExternalProviderConformance, ExternalProviderOwner,
        NominalDeclarationIdentity, TerminalIdentityIndex, TerminalSealedNativeIntrinsic,
    };

    fn sample_toolchain_fixed_image() -> ExternalProviderConformance {
        ExternalProviderConformance {
            requirement: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
            requirement_identity: TerminalIdentityIndex(2),
            requirement_package: None,
            numeric_intrinsic: None,
            sealed_intrinsic: Some(TerminalSealedNativeIntrinsic::FixedImage(
                FixedImageOperation::ProgramImageRetainedSuffixStart,
            )),
            requirement_schema: None,
            target: Some("uefi_x86_64".to_owned()),
            realization: CheckedMachineDeclaration {
                crypto_round: None,
                machine: NominalDeclarationIdentity::new(TerminalIdentityIndex(3)),
                state: NominalDeclarationIdentity::new(TerminalIdentityIndex(4)),
                semantic_declaration: TerminalIdentityIndex(5),
                parameter_types: Vec::new(),
                callable: TerminalIdentityIndex(6),
                result_type: TerminalIdentityIndex(7),
                contract: [1; 32],
                published_may_suspend: false,
                published_may_block: false,
                specialization: None,
            },
            realization_package: None,
            provider: Some(ExternalProviderOwner {
                declaration: NominalDeclarationIdentity::new(TerminalIdentityIndex(8)),
                identity: TerminalIdentityIndex(9),
                package: None,
            }),
            binding: ExternalBindingIdentity::CompilerIntrinsic,
        }
    }

    #[test]
    fn unowned_toolchain_sealed_intrinsic_rejects_package_or_non_intrinsic_rows() {
        let base = sample_toolchain_fixed_image();
        assert!(is_unowned_toolchain_sealed_intrinsic(&base));

        let pkg = PackageKeyIdentity::from_digest([7; 32]).unwrap();

        let mut owned_realization = base.clone();
        owned_realization.realization_package = Some(pkg);
        assert!(!is_unowned_toolchain_sealed_intrinsic(&owned_realization));

        let mut owned_requirement = base.clone();
        owned_requirement.requirement_package = Some(pkg);
        assert!(!is_unowned_toolchain_sealed_intrinsic(&owned_requirement));

        let mut owned_provider = base.clone();
        owned_provider.provider.as_mut().unwrap().package = Some(pkg);
        assert!(!is_unowned_toolchain_sealed_intrinsic(&owned_provider));

        let mut no_sealed = base.clone();
        no_sealed.sealed_intrinsic = None;
        assert!(!is_unowned_toolchain_sealed_intrinsic(&no_sealed));

        let mut non_intrinsic_binding = base;
        non_intrinsic_binding.binding = ExternalBindingIdentity::Syscall { number: 1 };
        assert!(!is_unowned_toolchain_sealed_intrinsic(
            &non_intrinsic_binding
        ));
    }

    #[test]
    fn representation_target_maps_native_wasm_and_alpha_profiles() {
        use super::representation_target;
        use review_evidence::record::{
            PackageReviewRepresentationArchitecture as Arch,
            PackageReviewRepresentationObjectFormat as Obj,
        };
        use target::TargetProfile;

        let mac_arm = representation_target(TargetProfile::MacosArm64).unwrap();
        assert_eq!(mac_arm.architecture, Arch::Aarch64);
        assert_eq!(mac_arm.object_format, Obj::MachO);
        assert_eq!(mac_arm.pointer_size, 8);

        let wasm32 = representation_target(TargetProfile::Wasm32WasiP2).unwrap();
        assert_eq!(wasm32.architecture, Arch::Wasm32);
        assert_eq!(wasm32.object_format, Obj::WasmComponent);
        assert_eq!(wasm32.pointer_size, 4);

        let alpha = representation_target(TargetProfile::AlphaBootstrap).unwrap();
        assert_eq!(alpha.architecture, Arch::Alpha);
        assert_eq!(alpha.object_format, Obj::AlphaTape);
        assert_eq!(alpha.pointer_size, 8);
        assert_eq!(alpha.pointer_alignment, 8);
    }
}
