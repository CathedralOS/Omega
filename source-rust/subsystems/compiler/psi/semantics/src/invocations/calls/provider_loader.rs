// Recognizes `{omega}/language/core/types/provider.omg`
// `ProviderLoader<R>::load_provider(image: @[u8], description: @[u8]) -> Provider<R>`
// for interpreted Psi runtime hosting by exact toolchain-authenticated
// `core_revision::PROVIDER` declaration ownership, parameter contract,
// `crashes? Trap`, and `Provider<R>` -> `ProviderStorage<R>` -> `{ operations, installation }`
// structural shapes.
//
// A user-authored `boundary trait ProviderLoader<R>` in any user package never
// carries the pinned `OwnerForm::ToolchainSource(&core_revision::PROVIDER)`
// declaration identities and is therefore never matched.

#![deny(clippy::wildcard_enum_match_arm)]

use semantic_vocabulary::{
    BoundaryCompletion, BoundaryRequirementKind, CallableContractId, IntegerSign, IntegerType,
    ScalarType, StructuralFieldId, StructuralTypeId,
};
use std::sync::OnceLock;
use terminal_psi::{
    BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
    BoundaryParameterKind, CheckedBoundaryExecution, CrashCause, StructuralAccess,
    StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity, StructuralTypeShape,
    TerminalModule,
};

/// One operation callable field inside a materialized closed trait operation
/// record `R` carried by `Provider<R>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderOperationFieldShape {
    pub field_id: StructuralFieldId,
    pub field_name: Box<str>,
    pub contract_id: CallableContractId,
}

/// Shape of the `operations` field inside `ProviderStorage<R>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProviderOperationsShape {
    /// Closed trait operation record whose live fields are all callable
    /// descriptors (`ScalarType::Callable(contract_id)`).
    CallableRecord {
        record_type: StructuralTypeId,
        operations: Box<[ProviderOperationFieldShape]>,
    },
    /// Legacy BA1-04 scalar `u64` operations slot kept for unit-test
    /// compatibility.
    LegacyU64,
}

/// Authenticated shape of `{omega}/language/core/types/provider.omg`'s
/// `ProviderLoader<R>::load_provider` boundary operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostedProviderLoaderShape {
    pub provider_type: StructuralTypeId,
    pub storage_field: StructuralFieldId,
    pub operations_field: StructuralFieldId,
    pub operations: ProviderOperationsShape,
    pub installation_field: StructuralFieldId,
    pub handle_field: StructuralFieldId,
}

fn core_provider_nominal(path: &str) -> String {
    use application_identity::type_identity::encoding::{CoordinateTag, atom, byte_atom, compound};
    use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
    use language_core::bundled_files::core_revision;

    compound(
        NameForm::Nominal,
        [
            byte_atom(OwnerForm::ToolchainSource, &core_revision::PROVIDER),
            atom(CoordinateTag::Path, path),
        ],
    )
}

fn core_provider_loader_state_declaration() -> &'static str {
    static DECLARATION: OnceLock<String> = OnceLock::new();
    DECLARATION.get_or_init(|| {
        core_provider_nominal("types/provider.omg::ProviderLoader::load_provider::entry")
    })
}

fn core_provider_loader_declaration() -> &'static str {
    static DECLARATION: OnceLock<String> = OnceLock::new();
    DECLARATION.get_or_init(|| core_provider_nominal("ProviderLoader"))
}

fn core_provider_type_declaration() -> &'static str {
    static DECLARATION: OnceLock<String> = OnceLock::new();
    DECLARATION.get_or_init(|| core_provider_nominal("types/provider.omg::Provider"))
}

fn core_provider_storage_type_declaration() -> &'static str {
    static DECLARATION: OnceLock<String> = OnceLock::new();
    DECLARATION.get_or_init(|| core_provider_nominal("types/provider.omg::ProviderStorage"))
}

fn core_provider_installation_type_declaration() -> &'static str {
    static DECLARATION: OnceLock<String> = OnceLock::new();
    DECLARATION.get_or_init(|| core_provider_nominal("types/provider.omg::ProviderInstallation"))
}

fn is_unsigned_64_scalar(scalar: ScalarType) -> bool {
    IntegerType::new(IntegerSign::Unsigned, 64)
        .is_ok_and(|integer_type| scalar == ScalarType::Integer(integer_type))
}

fn is_shared_byte_view(module: &TerminalModule, type_id: StructuralTypeId) -> bool {
    matches!(
        module.structural_type(type_id).map(|decl| &decl.shape),
        Some(StructuralTypeShape::ByteSequence(carrier)) if carrier.is_shared_readable_view()
    )
}

fn live_record_fields(
    declaration: &terminal_psi::StructuralTypeDeclaration,
) -> Option<Vec<&StructuralFieldDeclaration>> {
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    Some(
        fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .collect(),
    )
}

fn is_load_provider_callable_path(path: &str) -> bool {
    path == "ProviderLoader::load_provider"
        || path.starts_with("ProviderLoader::load_provider#")
        || path.starts_with("ProviderLoader<") && path.ends_with(">::load_provider")
}

fn has_exact_core_provider_loader_owner(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
) -> bool {
    let Some(checked) = boundary.declaration.as_ref() else {
        return false;
    };
    if module.identities.text(checked.source.state.identity())
        == Some(core_provider_loader_state_declaration())
    {
        return true;
    }
    let expected_loader = core_provider_loader_declaration();
    if let Some(service_id) = boundary.owning_service
        && let Some(service) = module.service(service_id)
    {
        let mut schemas = module
            .interfaces
            .service_schemas
            .iter()
            .filter(|schema| schema.application == service.identity);
        if let (Some(schema), None) = (schemas.next(), schemas.next())
            && module.identities.text(schema.declaration) == Some(expected_loader)
        {
            return true;
        }
    }
    if let Some(spec) = checked.source.specialization.as_ref()
        && let Some(template_decl) = module.identities.text(spec.template_semantic_declaration)
        && template_decl == core_provider_nominal("ProviderLoader::load_provider")
    {
        return true;
    }
    module
        .identities
        .text(checked.source.semantic_declaration)
        .is_some_and(|decl| decl == core_provider_nominal("ProviderLoader::load_provider"))
}

fn matches_core_provider_type(
    module: &TerminalModule,
    declaration: &terminal_psi::StructuralTypeDeclaration,
    expected_toolchain: &str,
    expected_with_file: &str,
    expected_bare: &str,
) -> bool {
    let Some(actual) = module.identities.text(declaration.declaration_identity) else {
        return false;
    };
    actual == expected_toolchain || actual == expected_with_file || actual == expected_bare
}

fn match_operations_shape(
    module: &TerminalModule,
    field: &StructuralFieldDeclaration,
) -> Option<ProviderOperationsShape> {
    match field.field_type {
        StructuralFieldType::Scalar(scalar) if is_unsigned_64_scalar(scalar) => {
            Some(ProviderOperationsShape::LegacyU64)
        }
        StructuralFieldType::Structural(record_type) => {
            let declaration = module.structural_type(record_type)?;
            let fields = live_record_fields(declaration)?;
            if fields.is_empty() {
                return None;
            }
            let mut operations = Vec::with_capacity(fields.len());
            for op_field in fields {
                let StructuralFieldType::Scalar(ScalarType::Callable(contract_id)) =
                    op_field.field_type
                else {
                    return None;
                };
                module.execution.callables.contract(contract_id)?;
                let field_name = module
                    .identities
                    .text(op_field.identity)
                    .filter(|name| !name.is_empty())?;
                operations.push(ProviderOperationFieldShape {
                    field_id: op_field.id,
                    field_name: Box::from(field_name),
                    contract_id,
                });
            }
            Some(ProviderOperationsShape::CallableRecord {
                record_type,
                operations: operations.into_boxed_slice(),
            })
        }
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Erased { .. } => None,
    }
}

/// Match `{omega}/language/core/types/provider.omg::ProviderLoader<R>::load_provider`
/// by exact toolchain-authenticated declaration ownership, parameter contract,
/// `crashes? Trap`, and `Provider<R>` -> `ProviderStorage<R>` -> `{ operations,
/// installation }` structural shapes.
pub fn hosted_provider_loader(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
) -> Option<HostedProviderLoaderShape> {
    if boundary.role != BoundaryDeclarationRole::Callable
        || boundary.kind != BoundaryRequirementKind::Trait
        || boundary.completion != BoundaryCompletion::NormalReturn
        || boundary.service_reach_is_installation_bound
        || !boundary.fixed_service_reach.is_empty()
        || boundary.crash_routes.is_empty()
        || !boundary
            .crash_routes
            .iter()
            .all(|route| route.cause == CrashCause::Trap)
        || !boundary.normal_qualifications.is_empty()
        || !boundary.content_guarantees.is_empty()
        || !boundary.program_local_root_introductions.is_empty()
        || !boundary.scalar_parameters.is_empty()
        || boundary.parameter_order
            != [
                BoundaryParameterKind::Structural,
                BoundaryParameterKind::Structural,
            ]
    {
        return None;
    }

    let checked = boundary.declaration.as_ref()?;
    if checked.execution != CheckedBoundaryExecution::Provider
        || checked.source.callable != boundary.identity
        || checked.source.machine != boundary.owner
    {
        return None;
    }

    let callable_matches = if let Some(spec) = checked.source.specialization.as_ref() {
        module
            .identities
            .text(spec.template_callable)
            .is_some_and(is_load_provider_callable_path)
    } else {
        let callable = module.identities.text(checked.source.callable)?;
        if checked.source.machine.identity() == checked.source.callable {
            is_load_provider_callable_path(callable)
        } else {
            let nominal = module.identities.text(checked.source.machine.identity())?;
            application_identity::type_identity::declared_callable_path(callable, nominal)
                .is_some_and(|path| is_load_provider_callable_path(&path))
                || is_load_provider_callable_path(callable)
        }
    };
    if !callable_matches || !has_exact_core_provider_loader_owner(module, boundary) {
        return None;
    }

    let [image_param, description_param] = boundary.structural_parameters.as_slice() else {
        return None;
    };
    let valid_shared_bytes = |param: &terminal_psi::StructuralParameterDeclaration| {
        param.access == StructuralAccess::SharedBorrow
            && param.multiplicity == StructuralMultiplicity::Unrestricted
            && param.qualifications.is_empty()
            && param.projected_qualifications.is_empty()
            && param.additional_input_qualifications.is_empty()
            && is_shared_byte_view(module, param.structural_type)
    };
    if !valid_shared_bytes(image_param) || !valid_shared_bytes(description_param) {
        return None;
    }

    let BoundaryMachineResult::Structural(result_decl) = &boundary.result else {
        return None;
    };
    if result_decl.multiplicity != StructuralMultiplicity::Affine
        || !result_decl.qualifications.is_empty()
    {
        return None;
    }

    let provider_decl = module.structural_type(result_decl.structural_type)?;
    if !matches_core_provider_type(
        module,
        provider_decl,
        "toolchain::Provider",
        core_provider_type_declaration(),
        &core_provider_nominal("Provider"),
    ) {
        return None;
    }
    let provider_fields = live_record_fields(provider_decl)?;
    let [storage_field] = provider_fields.as_slice() else {
        return None;
    };
    if module.identities.text(storage_field.identity) != Some("storage") {
        return None;
    }
    let StructuralFieldType::Structural(storage_type_id) = storage_field.field_type else {
        return None;
    };

    let storage_decl = module.structural_type(storage_type_id)?;
    if !matches_core_provider_type(
        module,
        storage_decl,
        "toolchain::ProviderStorage",
        core_provider_storage_type_declaration(),
        &core_provider_nominal("ProviderStorage"),
    ) {
        return None;
    }
    let storage_fields = live_record_fields(storage_decl)?;
    let [operations_field, installation_field] = storage_fields.as_slice() else {
        return None;
    };
    if module.identities.text(operations_field.identity) != Some("operations")
        || module.identities.text(installation_field.identity) != Some("installation")
    {
        return None;
    }
    let operations = match_operations_shape(module, operations_field)?;

    let StructuralFieldType::Structural(installation_type_id) = installation_field.field_type
    else {
        return None;
    };
    let installation_decl = module.structural_type(installation_type_id)?;
    if !matches_core_provider_type(
        module,
        installation_decl,
        "toolchain::ProviderInstallation",
        core_provider_installation_type_declaration(),
        &core_provider_nominal("ProviderInstallation"),
    ) {
        return None;
    }
    let installation_fields = live_record_fields(installation_decl)?;
    let [handle_field] = installation_fields.as_slice() else {
        return None;
    };
    if module.identities.text(handle_field.identity) != Some("handle") {
        return None;
    }
    let StructuralFieldType::Scalar(handle_scalar) = handle_field.field_type else {
        return None;
    };
    if !is_unsigned_64_scalar(handle_scalar) {
        return None;
    }

    Some(HostedProviderLoaderShape {
        provider_type: result_decl.structural_type,
        storage_field: storage_field.id,
        operations_field: operations_field.id,
        operations,
        installation_field: installation_field.id,
        handle_field: handle_field.id,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn load_provider_path_matching_rejects_spoofed_prefixes() {
        assert!(is_load_provider_callable_path(
            "ProviderLoader::load_provider"
        ));
        assert!(is_load_provider_callable_path(
            "ProviderLoader::load_provider#1"
        ));
        assert!(is_load_provider_callable_path(
            "ProviderLoader<MathOp>::load_provider"
        ));
        assert!(!is_load_provider_callable_path(
            "Fake::ProviderLoader::load_provider"
        ));
        assert!(!is_load_provider_callable_path("ProviderLoader::other"));
    }

    #[test]
    fn core_provider_declaration_uses_pinned_revision() {
        let loader_decl = core_provider_loader_declaration();
        assert!(loader_decl.contains("ProviderLoader"));
        assert!(!loader_decl.is_empty());
    }
}
