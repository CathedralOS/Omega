//! A receiving policy names exact requirements; review keeps their complete
//! service declaration, including methods to which the receiver grants nothing.
use super::super::telescope::SignatureScope;
use super::super::{
    calling, declarations::unavailable, input::PolicySource, providers::service_method_policy,
    semantic_bindings,
};
use build_providers::plans::{ServiceMethod, ServiceSchema};
use compiler::SelectedProviderResult;
use diagnostics::Diagnostic;
use review_evidence::record::PackageReviewTypeIdentity;
use review_evidence::record::{
    PackagePolicyServiceAuthority, PackagePolicyServiceSignature, PackagePolicyTerminalPermission,
    PackagePolicyTerminalPermissions, PackagePolicyTerminalService,
    PackageReviewSignatureParameter,
};
use semantic_vocabulary::PackageKeyIdentity;
use source_compiler::representations::source_state::signature::StateSignature;
use target::TargetProfile;

pub(in crate::planning::package_review) fn project(
    input: &PolicySource<'_>,
    selected: &SelectedProviderResult,
    target: TargetProfile,
    package: PackageKeyIdentity,
    opaque_selections: &[super::super::representations::SelectedOpaqueRecord],
) -> Result<PackagePolicyTerminalPermissions, Vec<Diagnostic>> {
    if input.sources().package_identity() != Some(package)
        || selected.target_profile() != Some(target)
    {
        return Err(unavailable(
            "the exact package and target for receiver permissions",
        ));
    }
    let mut policy = PackagePolicyTerminalPermissions {
        package,
        target,
        services: Vec::new(),
    };
    let mut grants = input
        .sources()
        .accepted_semantic_bindings()
        .iter()
        .filter(|binding| !binding.terminal_authority_permissions().is_empty())
        .peekable();
    if grants.peek().is_none() {
        return Ok(policy);
    }

    let native = selected.realization();
    let realized = compiler::RealizedServicePermissions::new(
        native.terminal_authority_permissions(),
        native.terminal_authority_permission_identities(),
    )
    .map_err(unavailable)?;
    let mut services: Vec<(
        review_evidence::record::PackageReviewServiceIdentity,
        ServiceSchema,
        PackagePolicyTerminalService,
    )> = Vec::new();
    for binding in grants {
        let (symbol, schema) = semantic_bindings::checked_service(input, selected, binding)?;
        let receiver = input.schema_effect_scope(symbol, &schema)?;
        let service = input.effect_identity(&receiver)?;
        let lookup = lookup_terminal_service(&services, &service);
        let slot = match lookup {
            Ok(slot) => slot,
            Err(slot) => {
                let declared = project_service(
                    input,
                    selected,
                    target,
                    &receiver,
                    &schema,
                    opaque_selections,
                )?;
                if slot == services.len() {
                    services.push((service, schema.clone(), declared));
                } else {
                    services.insert(slot, (service, schema.clone(), declared));
                }
                slot
            }
        };
        let (_, existing_schema, reviewed) = &mut services[slot];
        if *existing_schema != schema {
            return Err(unavailable(
                "one complete service schema for receiver permissions",
            ));
        }
        for grant in binding.terminal_authority_permissions() {
            let requirement = realized
                .supplied_requirement(binding, grant)
                .map_err(unavailable)?;
            let mut methods = schema
                .declaration
                .methods
                .iter()
                .zip(&reviewed.methods)
                .filter(|(method, _)| {
                    schema.identity_text(method.requirement_identity) == requirement
                });
            let (Some((_, method)), None) = (methods.next(), methods.next()) else {
                return Err(unavailable(
                    "one exact declaration for the permitted requirement",
                ));
            };
            reviewed.permissions.push(PackagePolicyTerminalPermission {
                requirement: method.requirement.clone(),
                permitted: grant.permitted().clone(),
            });
        }
    }
    for (_, _, mut service) in services {
        if service.permissions.len() > 1
            && !service
                .permissions
                .is_sorted_by(|a, b| a.requirement <= b.requirement)
        {
            service
                .permissions
                .sort_by(|a, b| a.requirement.cmp(&b.requirement));
        }
        if service
            .permissions
            .windows(2)
            .any(|pair| pair[0].requirement == pair[1].requirement)
        {
            return Err(unavailable(
                "distinct explicitly supplied receiver permissions",
            ));
        }
        policy.services.push(service);
    }
    Ok(policy)
}

fn lookup_terminal_service<A, B>(
    services: &[(review_evidence::record::PackageReviewServiceIdentity, A, B)],
    target: &review_evidence::record::PackageReviewServiceIdentity,
) -> Result<usize, usize> {
    let Some((last_service, _, _)) = services.last() else {
        return Err(0);
    };
    let last_index = services.len() - 1;
    match last_service.cmp(target) {
        std::cmp::Ordering::Less => return Err(services.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match services[0].0.cmp(target) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    if last_index == 1 {
        return Err(1);
    }
    match services[1..last_index].binary_search_by(|entry| entry.0.cmp(target)) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

fn lookup_signature_index<T>(signatures: &[(String, T)], identity: &str) -> Option<usize> {
    let first = signatures.first()?;
    match first.0.as_str().cmp(identity) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = signatures.len() - 1;
    if last_index == 0 {
        return None;
    }
    match signatures[last_index].0.as_str().cmp(identity) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return None;
    }
    signatures[1..last_index]
        .binary_search_by(|entry| entry.0.as_str().cmp(identity))
        .ok()
        .map(|offset| offset + 1)
}

fn project_service<'a>(
    input: &PolicySource<'a>,
    selected: &SelectedProviderResult,
    target: TargetProfile,
    receiver: &source_compiler::representations::source_state::trait_definition::AppliedTraitScope<
        'a,
    >,
    schema: &ServiceSchema,
    opaque_selections: &[super::super::representations::SelectedOpaqueRecord],
) -> Result<PackagePolicyTerminalService, Vec<Diagnostic>> {
    let source = input.typed();
    let slot = receiver.declaration;
    let symbol = slot.symbol;
    let service = input.effect_identity(receiver)?;
    let mut signatures: Vec<(String, &StateSignature)> = source
        .trait_machine_signatures(slot)
        .iter()
        .map(|signature| {
            (
                source.trait_requirement_callable_identity_text(slot, signature),
                signature,
            )
        })
        .collect();
    if signatures.len() > 1 && !signatures.is_sorted_by(|a, b| a.0 <= b.0) {
        signatures.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    }
    if signatures.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(unavailable(
            "a unique callable identity in the declared service",
        ));
    }
    let service_scope = SignatureScope::service(input, symbol)?;
    let static_parameters = input.scoped_parameters(symbol, &service_scope)?;
    let lifetime_parameter_count: u32 = slot
        .lifetime_parameters
        .len()
        .try_into()
        .map_err(|_| unavailable("a representable service lifetime count"))?;
    let schema_arguments = (0..static_parameters.len())
        .map(|ordinal| {
            review_evidence::record::PackageReviewTypeIdentity::service_parameter(ordinal)
                .map_err(|_| unavailable("the resolved identity of a service declaration binder"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    if signatures.len() != schema.declaration.methods.len() {
        return Err(unavailable(
            "the complete service method inventory for receiver permissions",
        ));
    }
    let mut used_signatures = vec![false; signatures.len()];
    let mut methods = Vec::with_capacity(signatures.len());
    for method in &schema.declaration.methods {
        let identity = schema.identity_text(method.requirement_identity);
        let sig_index = lookup_signature_index(&signatures, identity)
            .filter(|&idx| !used_signatures[idx])
            .ok_or_else(|| {
                unavailable("the original declaration of every permission-service method")
            })?;
        used_signatures[sig_index] = true;
        let signature = signatures[sig_index].1;
        let requirement = input.nominal(signature.symbol)?;
        let formals = source.state_signature_parameters(signature);
        if formals.len() != method.parameter_count
            || signature.return_type.is_valid() != method.has_result
            || signature.suspends != method.may_suspend
            || signature.blocks != method.may_block
            || signature.admitted_same_stack_bytes != method.admitted_same_stack_bytes
        {
            return Err(unavailable(
                "the same checked signature for every permission-service method",
            ));
        }
        let authority = service_authority(input, receiver, signature, method)?;
        let scope = service_scope.method(input, signature.symbol)?;
        let reviewed_signature = declaration_signature(
            input,
            signature,
            &scope,
            &schema_arguments,
            lifetime_parameter_count,
        )?;
        let mut reviewed = service_method_policy(
            method,
            schema,
            requirement,
            service.declaration.clone(),
            reviewed_signature,
            authority,
        );
        // Declaration-mode display uses the policy type identities, including
        // qualifications that the provider's runtime parameter names omit.
        reviewed.parameter_type_identities = reviewed
            .signature
            .parameters
            .iter()
            .map(|parameter| parameter.type_identity.canonical.clone())
            .collect();
        reviewed.result_type_identity = reviewed
            .signature
            .result
            .as_ref()
            .map(|ty| ty.canonical.clone());
        for retained in schema.calling_for_requirement(method.requirement_identity) {
            let mut matches =
                selected
                    .realization()
                    .calling_applications()
                    .iter()
                    .filter(|application| {
                        application.requirement_identity == identity
                            && application.abi == retained.abi
                            && application.report_fingerprint == retained.plan.report_fingerprint
                            && application.commitment == retained.plan.commitment.as_bytes()
                            && application.plan.contract_commitment_digest()
                                == retained.plan.promise.as_bytes()
                    });
            let (Some(application), None) = (matches.next(), matches.next()) else {
                return Err(unavailable(
                    "the checked calling application recorded in the permission schema",
                ));
            };
            reviewed.calling.push(calling::project(
                application,
                &reviewed,
                target,
                opaque_selections,
                &[],
            )?);
        }
        methods.push(reviewed);
    }
    Ok(PackagePolicyTerminalService {
        service,
        static_parameters,
        lifetime_parameter_count,
        methods,
        permissions: Vec::new(),
    })
}

/// A receiver may have no executable call or bodyless form for a foreign service.
/// Its accepted binding still names the complete checked service declaration.
fn service_authority<'a>(
    input: &PolicySource<'a>,
    receiver: &source_compiler::representations::source_state::trait_definition::AppliedTraitScope<
        'a,
    >,
    signature: &StateSignature,
    method: &ServiceMethod,
) -> Result<PackagePolicyServiceAuthority, Vec<Diagnostic>> {
    if signature.termination_guarantee.promises_termination() != method.terminates_guarantee
        || !method.termination_premises.is_empty()
        || matches!(&signature.termination_guarantee, source_declarations::TerminationGuarantee::Terminates{premises} if !premises.is_empty())
    {
        return Err(unavailable(
            "the checked progress contract of a permission-service method",
        ));
    }
    Ok(PackagePolicyServiceAuthority {
        service_reach: input.signature_service_reach(signature, Some(receiver))?,
        synchronous_invocations: input.signature_invocations(signature, Some(receiver))?,
        progress_premises: Vec::new(),
    })
}

fn declaration_signature(
    input: &PolicySource<'_>,
    signature: &StateSignature,
    scope: &SignatureScope,
    schema_arguments: &[PackageReviewTypeIdentity],
    lifetime_parameter_count: u32,
) -> Result<PackagePolicyServiceSignature, Vec<Diagnostic>> {
    let formals = input.typed().state_signature_parameters(signature);
    let parameters = formals
        .iter()
        .map(|formal| {
            Ok(PackageReviewSignatureParameter {
                name: formal.name.as_str().to_owned(),
                type_identity: input.scoped_type(signature.symbol, formal.type_reference, scope)?,
                is_const: formal.is_const,
                is_mutable: formal.is_mutable,
            })
        })
        .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
    Ok(PackagePolicyServiceSignature {
        schema_arguments: schema_arguments.to_vec(),
        schema_lifetime_parameter_count: lifetime_parameter_count,
        schema_lifetime_arguments: (0..lifetime_parameter_count).collect(),
        application_lifetime_parameter_count: 0,
        requirement_arguments: schema_arguments.to_vec(),
        requirement_lifetime_arguments: (0..lifetime_parameter_count).collect(),
        requirement_lifetime_parameter_count: signature
            .lifetime_parameters
            .len()
            .try_into()
            .map_err(|_| unavailable("the number of requirement lifetime parameters"))?,
        static_parameters: input.scoped_parameters(signature.symbol, scope)?,
        parameters,
        result: signature
            .return_type
            .is_valid()
            .then(|| input.scoped_type(signature.symbol, signature.return_type, scope))
            .transpose()?,
    })
}
