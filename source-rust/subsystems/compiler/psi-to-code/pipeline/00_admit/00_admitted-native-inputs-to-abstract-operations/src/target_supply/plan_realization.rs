// Support module for `target_supply` that builds target `ProviderPlan`s and
// direct boundary leaves from `ClosedLogicalProviders` and frozen execution
// inputs without reopening source files or treating retained code as roots.

use std::sync::Arc;

use build_providers::plans::{
    ProviderBinding, ProviderIdentityTable, ProviderPlan, ProviderPlanRow, ServiceSchema,
};
use semantic_vocabulary::BoundaryMachineId;
use terminal_psi::TerminalModule;

use super::realized_supply::{ProviderPlanRealizationInput, RealizedTargetSupply};
use crate::provider_rows::DirectBoundaryInput;

/// Normalized Build, calling-convention, and permission inputs for target supply.
/// Deliberately has no `Default` so incomplete inputs cannot appear empty.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetSupplyExecutionInputs {
    pub components: Option<PublishedComponentSuppliers>, // Verified supplier components for `CompositionMode::Independent` providers.
    pub calling_applications: Vec<calling_conventions::BoundaryCallingApplication>, // Evaluated calling-convention applications to attach to schemas.
    pub external_bindings: Vec<calling_conventions::ExternalBindingRow>, // Resolved foreign bindings keyed by requirement identity.
    pub evaluated_native_bindings: Vec<build_providers::plans::EvaluatedNativeBinding>, // Normalized Build locator receipts for this target.
    pub evaluated_binding_identities: terminal_psi::TerminalIdentityTable, // Identity table owning coordinates in `evaluated_native_bindings`.
    pub terminal_authority_permissions:
        Vec<build_providers::acceptance::ServiceTerminalAuthorityPermission>, // Admitted terminal-authority permissions for packages and primitives.
    pub terminal_authority_permission_identities: terminal_psi::TerminalIdentityTable, // Identity table owning coordinates in `terminal_authority_permissions`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublishedComponentSuppliers {
    pub receiver: Arc<terminal_codec::CanonicalTerminalArtifact>, // Receiving publication whose independent imports are admitted.
    pub suppliers: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        Arc<component_description::VerifiedComponent>,
    )>, // Sorted by `PackageKeyIdentity` for binary search in `supplier()`.
}

impl PublishedComponentSuppliers {
    pub fn supplier(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
    ) -> Option<&Arc<component_description::VerifiedComponent>> {
        self.suppliers
            .binary_search_by_key(&package, |(key, _)| *key)
            .ok()
            .map(|pos| &self.suppliers[pos].1)
    }
}

pub struct TargetSupplyRealizationRequest<'a> {
    inputs: TargetSupplyExecutionInputs,
    logical: &'a terminal_semantics::logical_providers::ClosedLogicalProviders,
    module: &'a TerminalModule,
    /// Module identity from the sealed artifact or hashed once by the caller.
    program: terminal_psi::TerminalPsiIdentity,
}

impl<'a> TargetSupplyRealizationRequest<'a> {
    /// Builds a request from a sealed artifact without re-hashing its module.
    #[cfg(feature = "test-support")]
    pub fn from_execution_inputs(
        artifact: terminal_codec::TerminalArtifactView<'a>,
        logical: &'a terminal_semantics::logical_providers::ClosedLogicalProviders,
        inputs: TargetSupplyExecutionInputs,
    ) -> Self {
        Self::for_identified_module(artifact.module(), artifact.identity(), logical, inputs)
    }

    /// `program` must be the identity of `module`: either its artifact's sealed
    /// identity or `terminal_psi_identity(module)`.
    pub(crate) fn for_identified_module(
        module: &'a TerminalModule,
        program: terminal_psi::TerminalPsiIdentity,
        logical: &'a terminal_semantics::logical_providers::ClosedLogicalProviders,
        inputs: TargetSupplyExecutionInputs,
    ) -> Self {
        Self {
            module,
            program,
            logical,
            inputs,
        }
    }
}

fn text(
    module: &TerminalModule,
    index: terminal_psi::TerminalIdentityIndex,
) -> Result<&str, String> {
    module
        .identities
        .text(index)
        .filter(|value| !value.is_empty())
        .ok_or_else(|| "provider realization contains an unresolved canonical declaration".into())
}

struct CallingApplicationIndex<'a> {
    applications: &'a [calling_conventions::BoundaryCallingApplication], // Caller-supplied applications indexed by `by_requirement`.
    by_requirement: Vec<(&'a str, usize)>, // Sorted `(requirement_identity, index)` pairs for partition-point lookup.
    verified: Vec<std::cell::Cell<bool>>, // Memoizes commitment recomputation so shared applications hash once.
}

impl<'a> CallingApplicationIndex<'a> {
    fn new(applications: &'a [calling_conventions::BoundaryCallingApplication]) -> Self {
        let mut by_requirement = applications
            .iter()
            .enumerate()
            .map(|(position, row)| (row.requirement_identity.as_str(), position))
            .collect::<Vec<_>>();
        if !by_requirement.is_sorted_by_key(|(requirement, _)| *requirement) {
            by_requirement.sort_unstable_by_key(|(requirement, _)| *requirement);
        }
        Self {
            applications,
            by_requirement,
            verified: vec![std::cell::Cell::new(false); applications.len()],
        }
    }

    fn verify_once(
        &self,
        position: usize,
    ) -> Result<&'a calling_conventions::BoundaryCallingApplication, String> {
        let application = &self.applications[position];
        if !self.verified[position].get() {
            if application.recomputed_commitment()? != application.commitment {
                return Err("provider calling application changes its complete commitment".into());
            }
            self.verified[position].set(true);
        }
        Ok(application)
    }
}

fn attach_calling(
    schema: &mut ServiceSchema,
    target: &str,
    index: &CallingApplicationIndex<'_>,
) -> Result<(), String> {
    attach_calling_with_abi(schema, target, index, None)
}

fn attach_calling_with_abi(
    schema: &mut ServiceSchema,
    target: &str,
    index: &CallingApplicationIndex<'_>,
    required_abi: Option<&semantic_vocabulary::CallingAbiIdentity>,
) -> Result<(), String> {
    use build_providers::plans::{
        BoundaryCallingPlanCommitment, BoundaryCallingPlanPromise, ServiceCallingApplication,
        ServiceCallingPlan,
    };
    let profile = target::TargetProfile::from_canonical_target_name(target)
        .map_err(|error| error.to_string())?;
    let native_target = profile.native_realization();
    if native_target.is_none() {
        let has_matching_applications = match required_abi {
            None => !index.applications.is_empty(),
            Some(expected_abi) => index
                .applications
                .iter()
                .any(|application| application.abi == *expected_abi),
        };
        if has_matching_applications {
            return Err("calling applications require a profile with a native realization".into());
        }
    }
    if native_target.is_some() && !index.applications.is_empty() {
        for method in &schema.declaration.methods {
            let req_text = schema
                .declaration
                .identities
                .text(method.requirement_identity);
            if req_text.is_empty() {
                continue;
            }
            let lookup_key = match required_abi {
                Some(expected_abi) => {
                    let base = expected_abi
                        .requirement_identity
                        .rsplit_once('#')
                        .filter(|(_, suffix)| {
                            !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
                        })
                        .map_or(expected_abi.requirement_identity.as_str(), |(base, _)| base);
                    if base != req_text {
                        continue;
                    }
                    expected_abi.requirement_identity.as_str()
                }
                None => req_text,
            };
            let first = index
                .by_requirement
                .partition_point(|(requirement, _)| *requirement < lookup_key);
            for (_, position) in index.by_requirement[first..]
                .iter()
                .take_while(|(requirement, _)| *requirement == lookup_key)
            {
                let application = &index.applications[*position];
                if Some(application.target) != native_target
                    || required_abi.is_some_and(|expected_abi| application.abi != *expected_abi)
                {
                    continue;
                }
                let application = index.verify_once(*position)?;
                let row = ServiceCallingApplication {
                    requirement: method.requirement_identity,
                    abi: application.abi.clone(),
                    plan: ServiceCallingPlan {
                        report_fingerprint: application.report_fingerprint,
                        commitment: BoundaryCallingPlanCommitment::from_digest(
                            application.commitment,
                        ),
                        promise: BoundaryCallingPlanPromise::from_digest(
                            application.plan.contract_commitment_digest(),
                        ),
                    },
                };
                let mut already_present = false;
                for existing in &schema.calling_applications {
                    if existing == &row {
                        already_present = true;
                    } else if existing.abi == row.abi {
                        return Err(
                            "provider calling declaration has competing selected applications"
                                .into(),
                        );
                    }
                }
                if !already_present {
                    schema.calling_applications.push(row);
                }
            }
        }
    }
    schema
        .validate_calling_applications()
        .map_err(str::to_owned)
}

pub use terminal_semantics::logical_providers::ProviderSelectionError as TargetSupplyRealizationError;

fn checked_plan(
    module: &TerminalModule,
    logical: &terminal_semantics::logical_providers::LogicalProvider,
    calling: &CallingApplicationIndex<'_>,
) -> Result<ProviderPlanRealizationInput, TargetSupplyRealizationError> {
    let choice = &logical.choice;
    let schema = &logical.schema;
    let provider = text(module, choice.provider_identity)?;
    let owner = text(module, choice.provider_declaration)?;
    let mut schema_value = ServiceSchema::from_declaration(Arc::clone(&schema.surface));
    attach_calling(&mut schema_value, &choice.target, calling)?;
    let mut identities = ProviderIdentityTable::default();
    let mut rows = Vec::with_capacity(logical.rows.len());
    let mut row_realizations = Vec::with_capacity(logical.rows.len());
    let mut row_executions = Vec::with_capacity(logical.rows.len());
    for row in &logical.rows {
        let method = schema
            .surface
            .methods
            .iter()
            .find(|method| {
                schema.surface.identity_text(method.requirement_identity) == row.requirement
            })
            .ok_or("logical provider row lost its declared service method")?;
        let (binding, declaration, execution) = match &row.realization {
            terminal_semantics::logical_providers::LogicalRealization::Checked(_) => (
                ProviderBinding::CheckedAdapter {
                    machine_identity: identities.intern(&row.machine),
                    machine_package_identity: row.machine_package,
                },
                None,
                None,
            ),
            terminal_semantics::logical_providers::LogicalRealization::External(position) => {
                let supply = module
                    .interfaces
                    .external_providers
                    .get(*position)
                    .ok_or("logical provider lost its checked external supply")?;
                let execution =
                    provider_correspondence::external_providers::canonical_external_execution(
                        supply,
                        &choice.target,
                    )?
                    .ok_or("selected external provider has no canonical execution")?;
                (
                    ProviderBinding::CompilerIntrinsic {
                        machine: row.machine.clone(),
                    },
                    Some(text(module, supply.realization.machine.identity())?.to_owned()),
                    Some(execution),
                )
            }
        };
        rows.push(ProviderPlanRow {
            method: method.name.clone(),
            requirement_identity: identities.intern(&row.requirement),
            declared_requirement_identity: identities.intern(&row.requirement),
            calling_signature: None,
            requirement_lifetime_partition: Vec::new(),
            admitted_same_stack_bytes: 0,
            binding,
        });
        row_realizations.push(declaration);
        row_executions.push(execution);
    }
    let provider_application = choice
        .provider_application
        .map(|identity| text(module, identity))
        .transpose()?
        .map(|identity| identities.intern(identity))
        .unwrap_or_default();
    let plan = ProviderPlan {
        name: terminal_semantics::logical_providers::satisfies_plan_name(
            &choice.target,
            schema.surface.identity_text(schema.surface.trait_name),
            provider,
        ),
        provider_type: provider.to_owned(),
        provider_declaration: Some(owner.to_owned()),
        row_numeric_realizations: row_realizations,
        provider_application,
        provider_type_package_identity: choice.provider_package,
        target: choice.target.clone(),
        schema: schema_value,
        identities,
        rows,
        origin_package_identity: logical.origin_package,
        origin_package: owner.to_owned(),
    };
    Ok(ProviderPlanRealizationInput {
        component: None,
        composition_mode: choice.composition_mode,
        schema_declaration: choice.schema_declaration,
        schema_application: choice.schema_application,
        declaration: plan,
        row_executions,
    })
}

// Target-family sealed intrinsics (Wasm and FixedImage) are published with
// `target: None` because logical provider validation forbids pinning them to
// one target. Restrict them to their own target families here so unrelated
// targets do not demand a provider selection that cannot exist.
fn external_provider_applies_to_target(
    row: &terminal_psi::ExternalProviderConformance,
    target: &str,
) -> bool {
    if row
        .target
        .as_deref()
        .is_some_and(|declared| declared != target)
    {
        return false;
    }
    match row.sealed_intrinsic {
        Some(terminal_psi::TerminalSealedNativeIntrinsic::Wasm(_)) => {
            language_core::sealed_intrinsics::WasmOperation::is_wasm_target(target)
        }
        Some(terminal_psi::TerminalSealedNativeIntrinsic::FixedImage(_)) => {
            target == language_core::sealed_intrinsics::FixedImageOperation::TARGET
        }
        Some(terminal_psi::TerminalSealedNativeIntrinsic::Hosted(_)) | None => true,
    }
}

fn direct_leaves(
    module: &TerminalModule,
    target: &str,
    calling: &CallingApplicationIndex<'_>,
    external: &[calling_conventions::ExternalBindingRow],
    evaluated: &[build_providers::plans::EvaluatedNativeBinding],
    evaluated_identities: &terminal_psi::TerminalIdentityTable,
    reached: &[BoundaryMachineId],
) -> Result<Vec<direct_boundary_bindings::DirectBoundaryLeaf>, String> {
    let mut leaves = Vec::new();
    let foreign_bindings = if external.is_empty() {
        Vec::new()
    } else {
        let mut rows = external
            .iter()
            .filter(|row| row.target_name == target)
            .collect::<Vec<_>>();
        if !rows.is_sorted_by_key(|row| row.requirement_identity.as_str()) {
            rows.sort_by_key(|row| row.requirement_identity.as_str());
        }
        rows
    };
    if module
        .interfaces
        .external_providers
        .iter()
        .any(|row| external_provider_applies_to_target(row, target))
    {
        let mut declarations = module
            .interfaces
            .boundary_machines
            .iter()
            .filter_map(|boundary| {
                boundary.declaration.as_ref().map(|source| {
                    (
                        (source.source.machine.identity(), source.source.callable),
                        boundary,
                    )
                })
            })
            .collect::<Vec<_>>();
        if !declarations.is_sorted_by_key(|(key, _)| *key) {
            declarations.sort_by_key(|(key, _)| *key);
        }
        let mut requirements = module
            .interfaces
            .boundary_machines
            .iter()
            .filter_map(|boundary| {
                boundary.declaration.as_ref().map(|source| {
                    (
                        (boundary.identity, source.source.machine.identity()),
                        boundary,
                    )
                })
            })
            .collect::<Vec<_>>();
        if !requirements.is_sorted_by_key(|(key, _)| *key) {
            requirements.sort_by_key(|(key, _)| *key);
        }
        let mut schemas = module.interfaces.service_schemas.iter().collect::<Vec<_>>();
        if !schemas.is_sorted_by_key(|schema| schema.declaration) {
            schemas.sort_by_key(|schema| schema.declaration);
        }
        for row in &module.interfaces.external_providers {
            if !external_provider_applies_to_target(row, target) {
                continue;
            }
            // Create a direct leaf only if Psi published a matching boundary machine.
            let key = (row.realization.machine.identity(), row.realization.callable);
            let begin = declarations.partition_point(|(candidate, _)| *candidate < key);
            let end =
                begin + declarations[begin..].partition_point(|(candidate, _)| *candidate == key);
            let mut declared = declarations[begin..end]
                .iter()
                .map(|(_, boundary)| *boundary)
                .filter(|boundary| {
                    boundary
                        .declaration
                        .as_ref()
                        .is_some_and(|declaration| declaration.source == row.realization)
                });
            let Some(declaration) = declared.next() else {
                continue;
            };
            if declared.next().is_some() {
                return Err(
                    "native external header has competing direct callable declarations".into(),
                );
            }
            row.validate(&module.identities)?;
            let requirement = text(module, row.requirement_identity)?;
            let key = (row.requirement_identity, row.requirement.identity());
            let begin = requirements.partition_point(|(candidate, _)| *candidate < key);
            let end =
                begin + requirements[begin..].partition_point(|(candidate, _)| *candidate == key);
            let [(_, required)] = &requirements[begin..end] else {
                return Err("native conformance has no unique exact required boundary".into());
            };
            // Sealed Core members have a revision-bound source owner and
            // a separate service schema. Resolve the latter only through
            // the exact provider selected for this target and application.
            let selected_schema = if row.sealed_intrinsic.is_some()
                && let Some(provider) = &row.provider
            {
                let application = required
                    .owning_service
                    .and_then(|id| module.service(id))
                    .ok_or("sealed native requirement lost its service application")?
                    .identity;
                let mut choices = module
                    .interfaces
                    .provider_selections
                    .iter()
                    .filter(|choice| {
                        choice.target == target
                            && choice.schema_application == application
                            && choice.provider_declaration == provider.declaration.identity()
                            && choice.provider_identity == provider.identity
                            && choice.provider_package == provider.package
                    });
                let (Some(choice), None) = (choices.next(), choices.next()) else {
                    return Err(
                        "sealed native member needs a unique selected service application".into(),
                    );
                };
                Some((choice.schema_declaration, application))
            } else {
                None
            };
            let owner =
                selected_schema.map_or(required.owner.identity(), |(declaration, _)| declaration);
            let begin = schemas.partition_point(|schema| schema.declaration < owner);
            let end =
                begin + schemas[begin..].partition_point(|schema| schema.declaration == owner);
            let mut matching_schemas = schemas[begin..end].iter().copied().filter(|schema| {
                selected_schema.is_none_or(|(_, application)| application == schema.application)
                    && schema.surface.trait_package_identity == row.requirement_package
                    && schema.surface.methods.iter().any(|method| {
                        schema.surface.identity_text(method.requirement_identity) == requirement
                    })
            });
            let schema = matching_schemas
                .next()
                .ok_or("native conformance has no complete canonical service schema")?;
            if matching_schemas.next().is_some() {
                return Err(
                    "native conformance has competing complete service applications".into(),
                );
            }
            module.service_schema(schema.declaration, schema.application)?;
            let method = schema
                .surface
                .methods
                .iter()
                .find(|method| {
                    schema.surface.identity_text(method.requirement_identity) == requirement
                })
                .ok_or("canonical native schema lost its required method")?;
            let callable = text(module, row.realization.callable)?;
            if text(module, declaration.identity)? != callable {
                return Err("native direct boundary changes the selected source callable".into());
            }
            let mut identities = ProviderIdentityTable::default();
            let requirement_id = identities.intern(requirement);
            let provider = row
                .provider
                .as_ref()
                .map(|provider| text(module, provider.identity))
                .transpose()?;
            let mut schema_value = ServiceSchema::from_declaration(Arc::clone(&schema.surface));
            attach_calling(&mut schema_value, target, calling)?;
            let begin = foreign_bindings
                .partition_point(|binding| binding.requirement_identity.as_str() < callable);
            let end = begin
                + foreign_bindings[begin..]
                    .partition_point(|binding| binding.requirement_identity == callable);
            let foreign = &foreign_bindings[begin..end];
            let (binding, execution) = match &row.binding {
                semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic => (
                    ProviderBinding::CompilerIntrinsic {
                        machine: callable.to_owned(),
                    },
                    direct_boundary_bindings::DirectBoundaryExecution::Intrinsic(
                        provider_correspondence::external_providers::canonical_external_execution(
                            row, target,
                        )?,
                    ),
                ),
                semantic_vocabulary::ExternalBindingIdentity::Syscall { number } => {
                    let execution = match foreign {
                        [binding]
                            if binding.binding
                                == (calling_conventions::ExternalBindingKind::Syscall {
                                    number: *number,
                                }) =>
                        {
                            Ok((**binding).clone())
                        }
                        [] => Err(vec![diagnostics::Diagnostic::error(
                            "selected native syscall needs its exact evaluated Build receipt and calling application",
                        ).with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid)]),
                        _ => {
                            return Err(
                                "native syscall has competing or incompatible physical binding rows"
                                    .into(),
                            );
                        }
                    };
                    (
                        ProviderBinding::Syscall { number: *number },
                        direct_boundary_bindings::DirectBoundaryExecution::Foreign(execution),
                    )
                }
            };
            let original = ProviderPlan {
                name: format!("direct-source:{target}:{callable}"),
                provider_type: provider.unwrap_or("").to_owned(),
                provider_application: Default::default(),
                provider_type_package_identity: row
                    .provider
                    .as_ref()
                    .and_then(|owner| owner.package),
                target: target.to_owned(),
                schema: schema_value,
                identities,
                rows: vec![ProviderPlanRow {
                    method: method.name.clone(),
                    requirement_identity: requirement_id,
                    declared_requirement_identity: requirement_id,
                    calling_signature: None,
                    requirement_lifetime_partition: Vec::new(),
                    admitted_same_stack_bytes: 0,
                    binding,
                }],
                origin_package_identity: row.realization_package,
                origin_package: text(module, row.realization.semantic_declaration)?.to_owned(),
                ..ProviderPlan::default()
            };
            let input = DirectBoundaryInput::from_checked(row, &module.identities)
                .map_err(|error| error.message)?;
            leaves.push(
                input
                    .finish(&original, execution)
                    .map_err(|error| error.message)?,
            );
        }
    }
    let evaluated_by_req = if foreign_bindings.is_empty() || evaluated.is_empty() {
        Vec::new()
    } else {
        let mut rows = evaluated
            .iter()
            .filter(|row| row.target().target_name() == target)
            .filter_map(|row| {
                let origin = row.receipt().build_origin()?;
                let req = evaluated_identities.text(origin.requirement_identity)?;
                Some((req, row))
            })
            .collect::<Vec<_>>();
        if !rows.is_sorted_by_key(|(req, _)| *req) {
            rows.sort_by_key(|(req, _)| *req);
        }
        rows
    };
    for &id in reached {
        let boundary = module
            .boundary_machine(id)
            .ok_or("plain native demand names an absent boundary")?;
        if boundary.kind != semantic_vocabulary::BoundaryRequirementKind::Trait {
            continue;
        }
        let requirement = text(module, boundary.identity)?;
        if foreign_bindings.is_empty() {
            continue;
        }
        let begin =
            foreign_bindings.partition_point(|row| row.requirement_identity.as_str() < requirement);
        let end = begin
            + foreign_bindings[begin..]
                .partition_point(|row| row.requirement_identity == requirement);
        let binding = match &foreign_bindings[begin..end] {
            [] => continue,
            [binding] => *binding,
            _ => {
                return Err(
                    "plain native requirement has competing retained external bindings".into(),
                );
            }
        };
        let schema = direct_boundary_bindings::DirectBoundaryLeaf::declared_schema(module, id)?;
        let eval_begin = evaluated_by_req.partition_point(|(req, _)| *req < requirement);
        let eval_end = eval_begin
            + evaluated_by_req[eval_begin..].partition_point(|(req, _)| *req == requirement);
        let [(_, receipt)] = &evaluated_by_req[eval_begin..eval_end] else {
            return Err("plain native requirement has no unique evaluated Build supply".into());
        };
        let signature =
            direct_boundary_bindings::DirectBoundaryLeaf::declared_calling_abi(module, id)?;
        let signature_requirement = text(module, signature.requirement_identity)?;
        // Strip lowering's `#<digits>` disambiguator so we can match back to
        // the unique declared method in the service surface.
        let declared_requirement = signature_requirement
            .rsplit_once('#')
            .filter(|(_, suffix)| {
                !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
            })
            .map_or(signature_requirement, |(base, _)| base);
        let mut methods = schema.surface.methods.iter().filter(|method| {
            schema.surface.identity_text(method.requirement_identity) == declared_requirement
        });
        let (Some(method), None) = (methods.next(), methods.next()) else {
            return Err("plain native requirement lost its exact complete service method".into());
        };
        let mut schema_value = ServiceSchema::from_declaration(Arc::clone(&schema.surface));
        let abi = signature.identity(&module.identities)?;
        attach_calling_with_abi(&mut schema_value, target, calling, Some(&abi))?;
        let mut identities = ProviderIdentityTable::default();
        let requirement_id = identities.intern(requirement);
        let declared_requirement_id = identities.intern(declared_requirement);
        let original = ProviderPlan {
            name: format!("direct-build:{target}:{requirement}"),
            target: target.to_owned(),
            schema: schema_value,
            identities,
            rows: vec![ProviderPlanRow {
                method: method.name.clone(),
                requirement_identity: requirement_id,
                declared_requirement_identity: declared_requirement_id,
                calling_signature: Some(signature.id),
                requirement_lifetime_partition: Vec::new(),
                admitted_same_stack_bytes: 0,
                binding: receipt.provider_binding(),
            }],
            origin_package_identity: receipt.receipt().producer_package(),
            origin_package: text(module, boundary.owner.identity())?.to_owned(),
            ..ProviderPlan::default()
        };
        let input = DirectBoundaryInput::from_boundary(
            module,
            boundary,
            schema.surface.trait_package_identity,
        )
        .map_err(|error| error.message)?;
        let leaf = input
            .finish(
                &original,
                direct_boundary_bindings::DirectBoundaryExecution::Foreign(Ok(binding.clone())),
            )
            .map_err(|error| error.message)?;
        leaf.validate_plain_execution(module, evaluated, evaluated_identities)?;
        leaves.push(leaf);
    }

    Ok(leaves)
}

pub(crate) enum TargetSupplyCoverage {
    Complete(RealizedTargetSupply),
    Incomplete {
        rows: super::SelectedProviderRealization,
        missing: Vec<BoundaryMachineId>,
    },
}

impl TargetSupplyCoverage {
    pub(crate) fn rows(&self) -> &super::SelectedProviderRealization {
        match self {
            Self::Complete(complete) => complete,
            Self::Incomplete { rows, .. } => rows,
        }
    }
}

#[cfg(feature = "test-support")]
pub fn realize_target_supply(
    request: TargetSupplyRealizationRequest<'_>,
) -> Result<RealizedTargetSupply, TargetSupplyRealizationError> {
    let target = request.logical.target().to_owned();
    match assess_target_supply_with_analyses(request, None)? {
        TargetSupplyCoverage::Complete(realization) => Ok(realization),
        TargetSupplyCoverage::Incomplete { missing, .. } => {
            Err(TargetSupplyRealizationError::MissingSupplies {
                target,
                boundaries: missing,
            })
        }
    }
}

pub(crate) fn assess_target_supply_with_analyses(
    request: TargetSupplyRealizationRequest<'_>,
    analyses: Option<&crate::execution::CallAnalysesAccess<'_, '_>>,
) -> Result<TargetSupplyCoverage, TargetSupplyRealizationError> {
    let module = request.module;
    let target = request.logical.target();
    let reached = request.logical.requirements();
    let inputs = request.inputs;
    let profile = target::TargetProfile::from_canonical_target_name(target)
        .map_err(|error| error.to_string())?;
    let program = request.program;
    request.logical.require_program(program)?;
    let logical = request.logical.providers();
    let mut plans = Vec::with_capacity(logical.len());
    // Sort reached boundaries once so provider coverage checks use binary search.
    let mut reached_order = reached
        .iter()
        .enumerate()
        .map(|(ordinal, boundary)| (*boundary, ordinal))
        .collect::<Vec<_>>();
    if !reached_order.is_sorted() {
        reached_order.sort_unstable();
    }
    let calling_index = CallingApplicationIndex::new(&inputs.calling_applications);
    let mut covered = vec![false; reached.len()];
    for selected in logical {
        let mut plan = checked_plan(module, selected, &calling_index)?;
        if let Some(components) = &inputs.components
            && selected.choice.composition_mode
                == semantic_vocabulary::source_selections::CompositionMode::Independent
        {
            if components.receiver.view().identity() != request.logical.program() {
                return Err("component imports belong to another receiving publication".into());
            }
            let supplier = selected
                .choice
                .provider_package
                .and_then(|package| components.supplier(package))
                .ok_or("independent provider has no separately verified supplier package")?;
            plan.component = Some(target_bound_proposal::ComponentImport::admit(
                components.receiver.view(),
                Arc::clone(supplier),
                &plan.declaration,
            )?);
        }
        plans.push(plan);
        for boundary in &selected.covered {
            let first = reached_order.partition_point(|(reached, _)| reached < boundary);
            for (_, ordinal) in reached_order[first..]
                .iter()
                .take_while(|(reached, _)| reached == boundary)
            {
                covered[*ordinal] = true;
            }
        }
    }
    // Reject two providers that claim the same inherited receiver with matching
    // calling promises, even if their owner-bound commitments differ.
    check_shared_receiver_conflicts(&plans)?;
    let mut direct_boundary_leaves = direct_leaves(
        module,
        target,
        &calling_index,
        &inputs.external_bindings,
        &inputs.evaluated_native_bindings,
        &inputs.evaluated_binding_identities,
        reached,
    )?;
    let primitive_schemas = direct_boundary_bindings::compiler_primitive_schemas(module)?;
    let primitive_leaves = crate::provider_rows::direct_compiler_primitive_leaves(
        module,
        &primitive_schemas,
        target,
        reached.iter().copied(),
    )
    .map_err(|diagnostics| {
        diagnostics
            .into_iter()
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>()
            .join("; ")
    })?;
    // Keep only primitive leaves not already supplied by an earlier leaf.
    let mut known_direct_leaf_keys: Vec<_> = direct_boundary_leaves
        .iter()
        .map(super::direct_leaf_key)
        .collect();
    if !known_direct_leaf_keys.is_sorted() {
        known_direct_leaf_keys.sort_unstable();
    }
    known_direct_leaf_keys.dedup();
    let mut joins = vec![false; primitive_leaves.len()];
    for (joined, leaf) in joins.iter_mut().zip(&primitive_leaves) {
        let key = super::direct_leaf_key(leaf);
        if known_direct_leaf_keys.last().is_none_or(|last| *last < key) {
            known_direct_leaf_keys.push(key);
            *joined = true;
        } else if let Err(slot) = known_direct_leaf_keys.binary_search(&key) {
            known_direct_leaf_keys.insert(slot, key);
            *joined = true;
        }
    }
    let mut access_view_boundaries: Option<Vec<semantic_vocabulary::BoundaryMachineId>> = None;
    let mut missing = Vec::new();
    for (ordinal, boundary) in reached.iter().enumerate() {
        if covered[ordinal] {
            continue;
        }
        let row = module
            .boundary_machine(*boundary)
            .ok_or("reached boundary has no genuine checked declaration")?;
        let known_access_boundaries = access_view_boundaries.get_or_insert_with(|| {
            let mut boundaries = Vec::new();
            for plan in &module.access.access_view_plans {
                for field in &plan.fields {
                    for operation in &field.operations {
                        boundaries.push(operation.boundary);
                    }
                }
            }
            if !boundaries.is_sorted() {
                boundaries.sort_unstable();
            }
            boundaries.dedup();
            boundaries
        });
        if known_access_boundaries.binary_search(boundary).is_ok() {
            continue;
        }
        let declaration = row
            .declaration
            .as_ref()
            .ok_or("reached boundary has no genuine checked declaration")?;
        // Worker operations and static interrupts are handled by the interpreter
        // or native worker/builtin checks, not ordinary provider leaves.
        if matches!(
            declaration.execution,
            terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
                | terminal_psi::CheckedBoundaryExecution::EmptyRunRelease
                | terminal_psi::CheckedBoundaryExecution::RunPartition(_)
                | terminal_psi::CheckedBoundaryExecution::RunSlice(_)
                | terminal_psi::CheckedBoundaryExecution::ByteRun(_)
                | terminal_psi::CheckedBoundaryExecution::ZeroedRun { .. }
                | terminal_psi::CheckedBoundaryExecution::CoreResident(_)
                | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                | terminal_psi::CheckedBoundaryExecution::CoreEach(_)
                | terminal_psi::CheckedBoundaryExecution::AlphaConsoleReadByte
                | terminal_psi::CheckedBoundaryExecution::AlphaConsoleWriteByte
        ) || declaration.execution.static_interrupt_operation().is_some()
            || (matches!(
                declaration.execution,
                terminal_psi::CheckedBoundaryExecution::AccessInitialize
                    | terminal_psi::CheckedBoundaryExecution::AccessMoveOut
                    | terminal_psi::CheckedBoundaryExecution::AccessRelocate
                    | terminal_psi::CheckedBoundaryExecution::AccessView
            ) && module
                .access
                .access_lifecycle_plans
                .iter()
                .any(|plan| plan.boundary == *boundary))
        {
            continue;
        }
        if terminal_semantics::hosted_program_launcher(module, row).is_some() {
            continue;
        }
        if !super::boundary_leaf_key(&module.identities, row.kind, declaration)
            .is_some_and(|key| known_direct_leaf_keys.binary_search(&key).is_ok())
        {
            missing.push(*boundary);
        }
    }
    let joined_primitives = primitive_leaves
        .iter()
        .zip(&joins)
        .filter_map(|(leaf, joined)| joined.then_some(leaf));
    super::realized_supply::validate_direct_leaves(
        module,
        target,
        &inputs,
        direct_boundary_leaves.iter().chain(joined_primitives),
        &primitive_leaves,
    )?;
    direct_boundary_leaves.extend(
        primitive_leaves
            .into_iter()
            .zip(joins)
            .filter_map(|(leaf, joined)| joined.then_some(leaf)),
    );
    let rows = super::SelectedProviderRealization::from_checked(
        module,
        program,
        profile,
        plans,
        direct_boundary_leaves,
        inputs,
        analyses,
    )
    .map_err(TargetSupplyRealizationError::ExistingDiagnostics)?;
    if missing.is_empty() {
        Ok(TargetSupplyCoverage::Complete(
            RealizedTargetSupply::from_complete_rows(rows),
        ))
    } else {
        Ok(TargetSupplyCoverage::Incomplete { rows, missing })
    }
}

fn check_shared_receiver_conflicts(
    plans: &[ProviderPlanRealizationInput],
) -> Result<(), TargetSupplyRealizationError> {
    for (index, left) in plans.iter().enumerate() {
        for right in &plans[index + 1..] {
            if left.declaration.same_selected_provider(&right.declaration) {
                continue;
            }
            check_shared_receiver_schema_conflicts(&[
                &left.declaration.schema,
                &right.declaration.schema,
            ])?;
        }
    }
    Ok(())
}

fn check_shared_receiver_schema_conflicts(schemas: &[&ServiceSchema]) -> Result<(), &'static str> {
    for (index, left) in schemas.iter().enumerate() {
        for right in &schemas[index + 1..] {
            if left.shares_receiver_application(right) {
                return Err(
                    "selected providers compete for a shared inherited receiver with agreeing calling promises",
                );
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::check_shared_receiver_schema_conflicts;
    use build_providers::plans::{
        BoundaryCallingPlanCommitment, BoundaryCallingPlanPromise, ServiceCallingApplication,
        ServiceCallingPlan, ServiceMethod, ServiceReceiverApplication, ServiceSchema,
        ServiceSurface,
    };
    use std::sync::Arc;

    fn schema_with_inherited_base(
        root_name: &str,
        promise_byte: u8,
        commitment_byte: u8,
    ) -> ServiceSchema {
        let mut surface = ServiceSurface::default();
        surface.trait_name = surface.identities.intern(root_name);
        let root_app = surface.identities.intern(root_name);
        let base_name = surface.identities.intern("Base");
        let base_app = surface.identities.intern("Base");
        let base_req = surface.identities.intern("Base::ping");
        surface.methods.push(ServiceMethod {
            name: "ping".into(),
            requirement_identity: base_req,
            parameter_type_identities: Vec::new(),
            result_type_identity: surface.identities.intern("u32"),
            ..ServiceMethod::default()
        });
        surface
            .receiver_applications
            .push(ServiceReceiverApplication {
                trait_name: surface.trait_name,
                trait_package_identity: None,
                application: root_app,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: vec![base_req],
            });
        surface
            .receiver_applications
            .push(ServiceReceiverApplication {
                trait_name: base_name,
                trait_package_identity: None,
                application: base_app,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: vec![base_req],
            });
        let mut schema = ServiceSchema::from_declaration(Arc::new(surface));
        schema.calling_applications.push(ServiceCallingApplication {
            requirement: base_req,
            abi: semantic_vocabulary::CallingAbiIdentity {
                requirement_identity: "Base::ping".into(),
                declaring_application: "Base".into(),
                operands: Vec::new(),
            },
            plan: ServiceCallingPlan {
                report_fingerprint: u64::from(commitment_byte),
                commitment: BoundaryCallingPlanCommitment::from_digest([commitment_byte; 32]),
                promise: BoundaryCallingPlanPromise::from_digest([promise_byte; 32]),
            },
        });
        schema
    }

    #[test]
    fn shared_inherited_receiver_compares_calling_promises() {
        let left = schema_with_inherited_base("Left", 1, 1);
        let right_same_promise = schema_with_inherited_base("Right", 1, 2);
        let right_distinct_promise = schema_with_inherited_base("Right", 2, 2);

        // Negative twin: matching calling promises conflict even with different commitments.
        let conflict = check_shared_receiver_schema_conflicts(&[&left, &right_same_promise])
            .expect_err("agreeing calling promises on shared Base must conflict");
        assert!(conflict.contains("shared inherited receiver"), "{conflict}");

        // Positive twin: distinct calling promises on shared Base do not conflict.
        check_shared_receiver_schema_conflicts(&[&left, &right_distinct_promise])
            .expect("distinct calling promises on shared Base must be admitted");
    }

    #[test]
    fn target_family_sealed_external_providers_filter_by_target() {
        use super::external_provider_applies_to_target;
        let placeholder = terminal_psi::TerminalIdentityIndex(0);
        let row =
            |target: Option<&str>, sealed_intrinsic| terminal_psi::ExternalProviderConformance {
                requirement: terminal_psi::NominalDeclarationIdentity::new(placeholder),
                requirement_identity: placeholder,
                requirement_package: None,
                numeric_intrinsic: None,
                sealed_intrinsic,
                requirement_schema: None,
                target: target.map(str::to_owned),
                realization: terminal_psi::CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: terminal_psi::NominalDeclarationIdentity::new(placeholder),
                    state: terminal_psi::NominalDeclarationIdentity::new(placeholder),
                    semantic_declaration: placeholder,
                    parameter_types: Vec::new(),
                    callable: placeholder,
                    result_type: placeholder,
                    contract: [1; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
                realization_package: None,
                provider: None,
                binding: semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic,
            };
        let wasm_row = row(
            None,
            Some(terminal_psi::TerminalSealedNativeIntrinsic::Wasm(
                language_core::sealed_intrinsics::WasmOperation::MemoryGrow,
            )),
        );
        assert!(external_provider_applies_to_target(
            &wasm_row,
            "wasm32_wasi"
        ));
        assert!(external_provider_applies_to_target(
            &wasm_row,
            "wasm64_freestanding"
        ));
        assert!(!external_provider_applies_to_target(
            &wasm_row,
            "windows_x86_64"
        ));
        assert!(!external_provider_applies_to_target(
            &wasm_row,
            "linux_x86_64"
        ));

        let fixed_image_row = row(
            None,
            Some(terminal_psi::TerminalSealedNativeIntrinsic::FixedImage(
                language_core::sealed_intrinsics::FixedImageOperation::ProgramStorageEntry,
            )),
        );
        assert!(external_provider_applies_to_target(
            &fixed_image_row,
            language_core::sealed_intrinsics::FixedImageOperation::TARGET
        ));
        assert!(!external_provider_applies_to_target(
            &fixed_image_row,
            "windows_x86_64"
        ));

        let hosted_row = row(
            None,
            Some(terminal_psi::TerminalSealedNativeIntrinsic::Hosted(
                language_core::sealed_intrinsics::HostedOperation::ProcessExit,
            )),
        );
        assert!(external_provider_applies_to_target(
            &hosted_row,
            "windows_x86_64"
        ));

        let pinned_row = row(Some("linux_x86_64"), None);
        assert!(external_provider_applies_to_target(
            &pinned_row,
            "linux_x86_64"
        ));
        assert!(!external_provider_applies_to_target(
            &pinned_row,
            "windows_x86_64"
        ));
    }
}
