pub(crate) mod applied_receivers {
    use crate::source_state::trait_definition::AppliedTraitScope;
    use diagnostics::Diagnostic;
    use service_surface::ServiceReceiverApplication;
    use service_surface::identities::ProviderIdentityTable;

    pub fn collect_scopes<'program>(
        program: &'program crate::source_state::TypedTrees,
        root: AppliedTraitScope<'program>,
    ) -> Result<Vec<AppliedTraitScope<'program>>, Diagnostic> {
        // A repeated parent application has the same descendants. Keep
        // its first declared order without walking every inheritance path.
        fn collect<'program>(
            program: &'program crate::source_state::TypedTrees,
            scope: AppliedTraitScope<'program>,
            scopes: &mut Vec<AppliedTraitScope<'program>>,
            active: &mut Vec<symbols::SymbolHandle>,
        ) -> Result<(), Diagnostic> {
            let declaration = scope.declaration.symbol;
            if active.contains(&declaration) {
                return Err(super::projection_failure(
                    program,
                    declaration,
                    "applied trait traversal has an inherited declaration cycle",
                ));
            }
            if let Some(existing) = scopes
                .iter()
                .find(|existing| existing.declaration.symbol == declaration)
            {
                return if existing.same_application(program, &scope) {
                    Ok(())
                } else {
                    Err(super::projection_failure(
                        program,
                        declaration,
                        "the receiver is inherited with different applications",
                    ))
                };
            }
            scopes.push(scope.clone());
            active.push(declaration);
            let parents = scope
                .parent_scopes(program)
                .map_err(|reason| super::projection_failure(program, declaration, reason))?;
            for parent in parents {
                collect(program, parent, scopes, active)?;
            }
            active.pop();
            Ok(())
        }
        let mut scopes = Vec::new();
        collect(program, root, &mut scopes, &mut Vec::new())?;
        Ok(scopes)
    }

    pub(crate) fn receiver_applications(
        program: &crate::source_state::TypedTrees,
        scopes: &[AppliedTraitScope<'_>],
        identities: &mut ProviderIdentityTable,
        region_projection: Option<
            &dyn Fn(
                crate::source_state::type_identity::identity_context::SignatureRegion,
            )
                -> crate::source_state::type_identity::identity_context::SignatureRegion,
        >,
    ) -> Result<Vec<ServiceReceiverApplication>, Diagnostic> {
        let mut applications = Vec::with_capacity(scopes.len());
        // Parents still distinguish service contracts when they add no methods.
        for scope in scopes {
            let unavailable =
                |reason| super::projection_failure(program, scope.declaration.symbol, reason);
            let type_parameters = program.trait_type_parameters(scope.declaration);
            let mut argument_identities = Vec::with_capacity(type_parameters.len());
            for parameter in type_parameters {
                let Some(identity) = scope.portable_parameter_identity_with_region_projection(
                    program,
                    parameter.symbol,
                    region_projection,
                ) else {
                    return Ok(Vec::new());
                };
                let text = program
                    .type_identity_text(identity)
                    .ok_or_else(|| unavailable("a receiver type argument has no exact identity"))?;
                argument_identities.push(identities.intern(&text));
            }
            let Some(lifetimes) = scope
                .portable_lifetime_arguments_with_region_projection(program, region_projection)
            else {
                return Ok(Vec::new());
            };
            let lifetime_argument_identities = lifetimes
                .iter()
                .map(|identity| Some(identities.intern(&program.type_identity_text(*identity)?)))
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| unavailable("a receiver lifetime has no exact identity"))?;
            let mut requirement_identities = Vec::new();
            scope.visit(program, &mut |declaring| {
                for signature in program.trait_machine_signatures(declaring.declaration) {
                    let identity =
                        identities.intern(&program.trait_requirement_callable_identity_text(
                            declaring.declaration,
                            signature,
                        ));
                    if !requirement_identities.contains(&identity) {
                        requirement_identities.push(identity);
                    }
                }
            });
            if requirement_identities.len() > 1
                && !requirement_identities
                    .is_sorted_by(|left, right| identities.text(*left) <= identities.text(*right))
            {
                requirement_identities.sort_unstable_by(|left, right| {
                    identities.text(*left).cmp(identities.text(*right))
                });
            }
            let application = scope
                .portable_application_identity_with_region_projection(program, region_projection)
                .and_then(|identity| program.type_identity_text(identity))
                .ok_or_else(|| unavailable("the receiver application has no exact identity"))?;
            applications.push(ServiceReceiverApplication {
                application: identities.intern(&application),
                trait_name: identities.intern(&program.trait_declaration_path(scope.declaration)),
                trait_package_identity: program
                    .symbols
                    .symbol_package_identity(scope.declaration.symbol),
                argument_identities,
                lifetime_argument_identities,
                requirement_identities,
            });
        }
        if let Some(ancestors) = applications.get_mut(1..)
            && ancestors.len() > 1
            && !ancestors.is_sorted_by(|left, right| {
                identities
                    .text(left.trait_name)
                    .cmp(identities.text(right.trait_name))
                    .then_with(|| {
                        left.trait_package_identity
                            .cmp(&right.trait_package_identity)
                    })
                    .is_le()
            })
        {
            ancestors.sort_by(|left, right| {
                identities
                    .text(left.trait_name)
                    .cmp(identities.text(right.trait_name))
                    .then_with(|| {
                        left.trait_package_identity
                            .cmp(&right.trait_package_identity)
                    })
            });
        }
        Ok(applications)
    }
}
pub(crate) mod correspondence {
    use super::{ProjectedServiceSurface, ProviderSchemaDeclaration};
    use crate::source_state::TypedTrees;
    use diagnostics::{Diagnostic, TypingRefusalKind};

    type SourceKey = (symbols::SymbolHandle, symbols::SymbolHandle);
    // Include generations in source order: reusing a slot does not reuse
    // the declaration that used to occupy it.
    fn source_key(source: SourceKey) -> ((u32, u32), (u32, u32)) {
        (
            (source.0.arena_index(), source.0.generation()),
            (source.1.arena_index(), source.1.generation()),
        )
    }
    type RequirementKey = (
        Option<semantic_vocabulary::PackageKeyIdentity>,
        crate::source_state::type_identity::CallableIdentityId,
    );

    struct SourceRequirementIdentity {
        source: SourceKey,
        identity: RequirementKey,
    }

    struct InheritedRequirements {
        rows: Vec<SourceRequirementIdentity>,
        by_source: Vec<usize>,
        by_identity: Vec<usize>,
    }

    impl InheritedRequirements {
        fn new(
            program: &TypedTrees,
            declarations: &[&crate::source_state::trait_definition::TraitDefinition],
        ) -> Self {
            let capacity = declarations
                .iter()
                .map(|declaration| program.trait_machine_signatures(declaration).len())
                .sum();
            let mut rows = Vec::with_capacity(capacity);
            for declaration in declarations {
                let package = program.symbols.symbol_package_identity(declaration.symbol);
                for candidate in program.trait_machine_signatures(declaration) {
                    if program.symbols.symbol_package_identity(candidate.symbol) == package {
                        rows.push(SourceRequirementIdentity {
                            source: (declaration.symbol, candidate.symbol),
                            identity: (
                                package,
                                program.trait_requirement_callable_identity(declaration, candidate),
                            ),
                        });
                    }
                }
            }
            // Keep the first source signature when malformed input repeats
            // its coordinates, as the ordinary source lookup does. Equal
            // canonical keys stay separate so ambiguity still refuses.
            let mut by_source = (0..rows.len()).collect::<Vec<_>>();
            let mut by_identity = (0..rows.len()).collect::<Vec<_>>();
            if rows.len() > 1 {
                if !by_source
                    .is_sorted_by_key(|position| (source_key(rows[*position].source), *position))
                {
                    by_source.sort_unstable_by_key(|position| {
                        (source_key(rows[*position].source), *position)
                    });
                }
                if !by_identity.is_sorted_by_key(|position| rows[*position].identity) {
                    by_identity.sort_unstable_by_key(|position| rows[*position].identity);
                }
            }
            Self {
                rows,
                by_source,
                by_identity,
            }
        }

        fn source_identity(
            &self,
            source: super::ServiceRequirementSource,
        ) -> Option<crate::source_state::type_identity::CallableIdentityId> {
            let key = (source.declaring_trait, source.symbol);
            if self.by_source.len() <= 1 {
                let row = self.rows.first()?;
                return (row.source == key).then_some(row.identity.1);
            }
            let target = source_key(key);
            let first = self
                .by_source
                .partition_point(|position| source_key(self.rows[*position].source) < target);
            let row = &self.rows[*self.by_source.get(first)?];
            (row.source == key).then_some(row.identity.1)
        }

        fn has_unique_source(&self, key: RequirementKey, symbol: symbols::SymbolHandle) -> bool {
            if self.by_identity.len() <= 1 {
                return self
                    .rows
                    .first()
                    .is_some_and(|row| row.identity == key && row.source.1 == symbol);
            }
            let first = self
                .by_identity
                .partition_point(|position| self.rows[*position].identity < key);
            let Some(position) = self.by_identity.get(first) else {
                return false;
            };
            let row = &self.rows[*position];
            row.identity == key
                && row.source.1 == symbol
                && self
                    .by_identity
                    .get(first + 1)
                    .is_none_or(|position| self.rows[*position].identity != key)
        }
    }

    pub(crate) fn validate(
        program: &TypedTrees,
        projection: &ProjectedServiceSurface,
    ) -> Result<(), Diagnostic> {
        if projection.declaration.methods.len() != projection.requirements.len() {
            return Err(
                Diagnostic::error("service row lost its ordered source correspondence")
                    .with_refusal_kind(TypingRefusalKind::ServiceProjectionInvalid),
            );
        }
        let owner = match projection.schema {
            ProviderSchemaDeclaration::BoundaryTrait(owner) => owner,
            ProviderSchemaDeclaration::BoundaryOperator(member) => {
                let Some((owner, _)) = program.boundary_token_requirement(member) else {
                    return Ok(());
                };
                if !matches!(projection.requirements.as_slice(), [source] if source.declaring_trait == owner.symbol && source.symbol == member)
                {
                    return Err(Diagnostic::error(
                        "the projected token is not its declaring trait's exact requirement",
                    )
                    .with_refusal_kind(TypingRefusalKind::ServiceProjectionInvalid));
                }
                owner.symbol
            }
            _ => return Ok(()),
        };
        let traits = program.traits();
        let mut pending = vec![owner];
        let mut visited = Vec::new();
        let mut declarations = Vec::new();
        while let Some(symbol) = pending.pop() {
            if visited.contains(&symbol) {
                continue;
            }
            visited.push(symbol);
            let mut matches = program
                .tables
                .traits
                .positions_for_symbol(program.roots.traits, symbol)
                .map(|position| traits.at(position));
            let Some(declaration) = matches.next() else {
                return Err(
                    Diagnostic::error("service inheritance has no exact declaration")
                        .with_refusal_kind(TypingRefusalKind::ServiceProjectionInvalid),
                );
            };
            if matches.next().is_some() {
                return Err(
                    Diagnostic::error("service inheritance has ambiguous declarations")
                        .with_refusal_kind(TypingRefusalKind::ServiceProjectionInvalid),
                );
            }
            declarations.push(declaration);
            pending.extend(
                program
                    .trait_requirements(declaration)
                    .iter()
                    .map(|parent| parent.symbol),
            );
        }
        // A single row needs one scan. Repeated queries justify preparing
        // the inherited family's exact keys once, without a program-wide
        // cache or copies of the normalized identity text.
        let inherited = (projection.requirements.len() > 1)
            .then(|| InheritedRequirements::new(program, &declarations));
        for (method, source) in projection
            .declaration
            .methods
            .iter()
            .zip(&projection.requirements)
        {
            let identity = if let Some(identity) = inherited
                .as_ref()
                .and_then(|inherited| inherited.source_identity(*source))
            {
                identity
            } else {
                // Keep the source owner's lookup and its exact refusal for
                // coordinates absent from the inherited declaration rows,
                // including refined and closed requirement applications.
                let owner = program
                    .trait_definition_by_symbol(source.declaring_trait)
                    .ok_or_else(|| {
                        Diagnostic::error("service row lost its exact declaring trait")
                            .with_refusal_kind(TypingRefusalKind::ServiceProjectionInvalid)
                    })?;
                let signature = program
                    .trait_machine_signature_by_symbol(owner, source.symbol)
                    .ok_or_else(|| {
                        Diagnostic::error("service row lost its exact declared requirement")
                            .with_refusal_kind(TypingRefusalKind::ServiceProjectionInvalid)
                    })?;
                program.trait_requirement_callable_identity(owner, signature)
            };
            let is_exact = if let Some(inherited) = &inherited {
                let key = (method.requirement_owner_package_identity, identity);
                inherited.has_unique_source(key, source.symbol)
            } else {
                let mut matches = declarations.iter().flat_map(|declaration| {
                    program
                        .trait_machine_signatures(declaration)
                        .iter()
                        .filter_map(move |candidate| {
                            (program.symbols.symbol_package_identity(declaration.symbol)
                                == method.requirement_owner_package_identity
                                && program.symbols.symbol_package_identity(candidate.symbol)
                                    == method.requirement_owner_package_identity
                                && program
                                    .trait_requirement_callable_identity(declaration, candidate)
                                    == identity)
                                .then_some(candidate.symbol)
                        })
                });
                matches.next() == Some(source.symbol) && matches.next().is_none()
            };
            if !is_exact {
                return Err(Diagnostic::error(
                    "service row has no unique exact inherited requirement",
                )
                .with_refusal_kind(TypingRefusalKind::ServiceProjectionInvalid));
            }
        }
        Ok(())
    }
}

// Schema reading and service publication use the same original parent
// applications; neither may flatten inherited members by their names.
pub use applied_receivers::collect_scopes as inherited_scopes;

use super::ProviderSchemaDeclaration;
use crate::source_state::boundary_completions::boundary_requirement_completion;
use crate::source_state::operator::boundary_operator_requirement_identity;
use crate::source_state::types::DomainConstraint;
use service_surface::identities::ProviderIdentityTable;
use std::sync::Arc;

pub struct ProjectedServiceSurface<'program> {
    program: &'program crate::source_state::TypedTrees,
    pub declaration: Arc<ServiceSurface>,
    pub schema: ProviderSchemaDeclaration,
    pub argument_owner: symbols::SymbolHandle,
    pub requirements: Vec<ServiceRequirementSource>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ServiceRequirementSource {
    pub declaring_trait: symbols::SymbolHandle,
    pub symbol: symbols::SymbolHandle,
}

impl ProjectedServiceSurface<'_> {
    pub fn validate_correspondence(&self) -> Result<(), diagnostics::Diagnostic> {
        correspondence::validate(self.program, self)
    }
}

use crate::source_state::invocations::InvocationTarget;
use crate::source_state::provider_declarations::ProviderPlanningContext;
use crate::source_state::trait_definition::{AppliedTraitScope, AppliedTypeReference};
use service_surface::ServiceEntryAuthorityFlow;
use service_surface::ServiceEntryClaim;
use service_surface::ServiceProgressEstablishmentRoute;
use service_surface::ServiceProgressEstablishmentRouteKind;
use service_surface::ServiceProgressPremise;
use service_surface::ServiceProgressSubject;
use service_surface::ServiceResultClaim;
use service_surface::ServiceSurface;
use service_surface::{ServiceMethod, ServiceSynchronousInvocation};

pub(super) fn projection_failure(
    program: &crate::source_state::TypedTrees,
    symbol: symbols::SymbolHandle,
    reason: impl std::fmt::Display,
) -> diagnostics::Diagnostic {
    let path = program.symbols.display_path(symbol, "::");
    let diagnostic = diagnostics::Diagnostic::error(format!(
        "cannot read service contract for `{path}`: {reason}"
    ))
    .with_refusal_kind(diagnostics::TypingRefusalKind::ServiceProjectionInvalid);
    if let Some(span) = program.symbols.symbol_provenance_source_span(symbol) {
        diagnostic.with_source_span(span)
    } else {
        diagnostic
    }
}

pub fn from_typed<'program>(
    context: ProviderPlanningContext<'program>,
    trait_definition: &'program crate::source_state::trait_definition::TraitDefinition,
) -> Result<ProjectedServiceSurface<'program>, diagnostics::Diagnostic> {
    from_typed_application(context, AppliedTraitScope::abstract_scope(trait_definition))
}

pub fn from_typed_application<'program>(
    context: ProviderPlanningContext<'program>,
    root: AppliedTraitScope<'program>,
) -> Result<ProjectedServiceSurface<'program>, diagnostics::Diagnostic> {
    from_typed_application_with_regions(context, root, false)
}

/// Project a canonical boundary service schema for the service namespace
/// (`reaches`, `invokes`, `ServiceDeclaration`): captured caller lifetimes in
/// the service application are alpha-canonicalized in encounter order to
/// `region(owner(schema), ordinal(0..K))` and method binders shift to `K..`.
pub fn from_typed_service_application<'program>(
    context: ProviderPlanningContext<'program>,
    root: AppliedTraitScope<'program>,
) -> Result<ProjectedServiceSurface<'program>, diagnostics::Diagnostic> {
    from_typed_application_with_regions(context, root, true)
}

fn from_typed_application_with_regions<'program>(
    context: ProviderPlanningContext<'program>,
    root: AppliedTraitScope<'program>,
    canonical_service_regions: bool,
) -> Result<ProjectedServiceSurface<'program>, diagnostics::Diagnostic> {
    let program = context.typed;
    let trait_definition = root.declaration;
    let symbol = trait_definition.symbol;
    if !trait_definition.is_boundary {
        return Err(projection_failure(
            program,
            symbol,
            "the trait is not a boundary",
        ));
    }
    if !context.contains(symbol) {
        return Err(projection_failure(
            program,
            symbol,
            format_args!(
                "the trait is outside the {:?} dependency scope",
                context.scope
            ),
        ));
    }
    let mut methods = Vec::new();
    let mut requirements = Vec::new();
    let mut identities = ProviderIdentityTable::default();
    let argument_owner = if program.trait_type_parameters(trait_definition).is_empty() {
        trait_definition.symbol
    } else {
        root.argument_owner
    };
    let memberships = super::memberships::ServiceMemberships::new(program);
    let scopes = applied_receivers::collect_scopes(program, root)?;
    let canonical = canonical_service_regions
        .then(crate::source_state::type_identity::CanonicalServiceRegions::new);
    if let Some(canonical) = &canonical
        && let Some(root_scope) = scopes.first()
    {
        let project = |region| canonical.project_application(region);
        let _ = root_scope
            .portable_application_identity_with_region_projection(program, Some(&project));
    }
    let project_method = canonical
        .as_ref()
        .map(|canonical| move |region| canonical.project_method(region));
    let method_projection: Option<
        &dyn Fn(
            crate::source_state::type_identity::identity_context::SignatureRegion,
        ) -> crate::source_state::type_identity::identity_context::SignatureRegion,
    > = project_method.as_ref().map(|project| project as &_);
    for scope in scopes.iter().rev() {
        collect_service_methods(
            program,
            scope,
            program.trait_machine_signatures(scope.declaration).iter(),
            &mut requirements,
            &mut methods,
            &mut identities,
            &memberships,
            method_projection,
        )?;
    }
    let receiver_applications = if let Some(canonical) = &canonical {
        let project = |region| canonical.project_application(region);
        applied_receivers::receiver_applications(program, &scopes, &mut identities, Some(&project))?
    } else {
        applied_receivers::receiver_applications(program, &scopes, &mut identities, None)?
    };
    Ok(ProjectedServiceSurface {
        program,
        schema: ProviderSchemaDeclaration::BoundaryTrait(trait_definition.symbol),
        argument_owner,
        requirements,
        declaration: Arc::new(ServiceSurface {
            trait_name: identities.intern(&program.trait_declaration_path(trait_definition)),
            trait_package_identity: program
                .symbols
                .symbol_package_identity(trait_definition.symbol),
            identities,
            receiver_applications,
            methods,
        }),
    })
}

/// A choice for one overloaded name retains each original requirement's
/// receiver, checked contract and package independently.
pub fn from_boundary_token<'program>(
    context: ProviderPlanningContext<'program>,
    symbol: symbols::SymbolHandle,
) -> Result<ProjectedServiceSurface<'program>, diagnostics::Diagnostic> {
    let program = context.typed;
    let Some((owner, signature)) = program.boundary_token_requirement(symbol) else {
        let operator = crate::source_state::operator::declaration_by_symbol(program, symbol)
            .ok_or_else(|| {
                projection_failure(program, symbol, "the token has no boundary declaration")
            })?;
        return from_typed_operator(context, operator);
    };
    if !context.contains(symbol) {
        return Err(projection_failure(
            program,
            symbol,
            "the boundary requirement is outside the selected scope",
        ));
    }
    let scope = AppliedTraitScope::abstract_scope(owner);
    let mut identities = ProviderIdentityTable::default();
    let mut methods = Vec::new();
    let mut requirements = Vec::new();
    collect_service_methods(
        program,
        &scope,
        std::iter::once(signature),
        &mut requirements,
        &mut methods,
        &mut identities,
        &super::memberships::ServiceMemberships::new(program),
        None,
    )?;
    let [method] = methods.as_slice() else {
        return Err(projection_failure(
            program,
            symbol,
            "the token must project one original requirement",
        ));
    };
    let requirement = method.requirement_identity;
    let application = scope
        .portable_application_identity(program)
        .and_then(|identity| program.type_identity_text(identity))
        .ok_or_else(|| {
            projection_failure(
                program,
                symbol,
                "the token receiver has no exact application",
            )
        })?;
    let application = identities.intern(&application);
    let package = method.requirement_owner_package_identity;
    let receiver_name = identities.intern(&method.requirement_owner);
    let receiver = service_surface::ServiceReceiverApplication {
        application,
        trait_name: receiver_name,
        trait_package_identity: package,
        argument_identities: Vec::new(),
        lifetime_argument_identities: Vec::new(),
        requirement_identities: vec![requirement],
    };
    // The selected slot is the exact member. The method still belongs to
    // the real trait receiver used to validate and install its proved row.
    let slot = service_surface::ServiceReceiverApplication {
        trait_name: requirement,
        ..receiver.clone()
    };
    Ok(ProjectedServiceSurface {
        program,
        schema: ProviderSchemaDeclaration::BoundaryOperator(symbol),
        argument_owner: owner.symbol,
        requirements,
        declaration: Arc::new(ServiceSurface {
            trait_name: requirement,
            trait_package_identity: package,
            receiver_applications: vec![slot, receiver],
            identities,
            methods,
        }),
    })
}

pub fn from_typed_operator<'program>(
    context: ProviderPlanningContext<'program>,
    operator: &crate::source_state::operator::OperatorDefinition,
) -> Result<ProjectedServiceSurface<'program>, diagnostics::Diagnostic> {
    let program = context.typed;
    if !context.contains(operator.symbol) || !operator.is_boundary {
        return Err(projection_failure(
            program,
            operator.symbol,
            "the operator is not an admitted boundary declaration",
        ));
    }
    let mut identities = ProviderIdentityTable::default();
    let requirement_identity_text = boundary_operator_requirement_identity(program, operator);
    let requirement_identity = identities.intern(&requirement_identity_text);
    let package_identity = program.symbols.symbol_package_identity(operator.symbol);
    let operator_params = program.operator_parameters(operator);
    Ok(ProjectedServiceSurface {
        program,
        schema: ProviderSchemaDeclaration::BoundaryOperator(operator.symbol),
        argument_owner: operator.symbol,
        requirements: vec![ServiceRequirementSource {
            declaring_trait: symbols::SymbolHandle::invalid(),
            symbol: operator.symbol,
        }],
        declaration: Arc::new(ServiceSurface {
            trait_name: requirement_identity,
            receiver_applications: vec![service_surface::ServiceReceiverApplication {
                application: requirement_identity,
                trait_name: requirement_identity,
                trait_package_identity: package_identity,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: vec![requirement_identity],
            }],
            trait_package_identity: package_identity,
            methods: vec![ServiceMethod {
                completion: boundary_requirement_completion(program, operator.symbol),
                name: "realize".to_owned(),
                requirement_owner: requirement_identity_text,
                requirement_owner_package_identity: package_identity,
                requirement_identity,
                parameter_count: operator_params.len(),
                declared_type_signature: service_surface::declared_type_signature(
                    operator_params.iter().map(|parameter| {
                        program.package_qualified_type_identity_text(parameter.type_reference)
                    }),
                    &program.package_qualified_type_identity_text(operator.return_type),
                )
                .map_err(|reason| projection_failure(program, operator.symbol, reason))?,
                parameter_type_identities: operator_params
                    .iter()
                    .map(|parameter| {
                        identities.intern(
                            &program.normalized_type_identity_text(parameter.type_reference),
                        )
                    })
                    .collect(),
                entry_claims: Vec::new(),
                has_result: operator.return_type.is_valid(),
                result_type_identity: operator
                    .return_type
                    .is_valid()
                    .then(|| {
                        identities
                            .intern(&program.normalized_type_identity_text(operator.return_type))
                    })
                    .unwrap_or_default(),
                result_claims: Vec::new(),
                domain_memberships: super::memberships::ServiceMemberships::new(program)
                    .collect(operator.symbol, operator_params, operator.contracts, None)
                    .map_err(|reason| projection_failure(program, operator.symbol, reason))?,
                service_reach: Vec::new(),
                synchronous_invocations: Vec::new(),
                may_suspend: false,
                may_block: false,
                admitted_same_stack_bytes: 0,
                terminates_guarantee: false,
                termination_premises: Vec::new(),
            }],
            identities,
        }),
    })
}

pub fn from_typed_boundary_requirement<'program>(
    context: ProviderPlanningContext<'program>,
    requirement: &crate::source_state::machine::Machine,
) -> Result<ProjectedServiceSurface<'program>, diagnostics::Diagnostic> {
    if !context.contains(requirement.symbol)
        || !requirement.symbol.is_valid()
        || requirement.supply_mode != source_declarations::MachineSupplyMode::TopLevelRequirement
        || requirement.body_is_present
    {
        return Err(projection_failure(
            context.typed,
            requirement.symbol,
            "the machine is not an admitted bodyless boundary requirement",
        ));
    }
    project_boundary_machine_schema(
        context,
        requirement,
        ProviderSchemaDeclaration::BoundaryRequirement(requirement.symbol),
    )
}

pub fn project_boundary_machine_schema<'program>(
    context: ProviderPlanningContext<'program>,
    requirement: &crate::source_state::machine::Machine,
    schema: ProviderSchemaDeclaration,
) -> Result<ProjectedServiceSurface<'program>, diagnostics::Diagnostic> {
    let program = context.typed;
    let [entry] = program
        .machine_states(requirement)
        .as_array()
        .ok_or_else(|| {
            projection_failure(
                program,
                requirement.symbol,
                "the boundary machine has no unique entry declaration",
            )
        })?;
    let requirement_path = program.symbols.display_path(requirement.symbol, "::");
    let (requirement_owner, method_name) = requirement_path.rsplit_once("::").ok_or_else(|| {
        projection_failure(
            program,
            requirement.symbol,
            "the boundary machine has no exact owning path",
        )
    })?;
    if requirement_owner.is_empty() || method_name.is_empty() {
        return Err(projection_failure(
            program,
            requirement.symbol,
            "the boundary machine has an empty owner or member identity",
        ));
    }
    let requirement_identity = program
        .machine_callable_identity_text(requirement)
        .ok_or_else(|| {
            projection_failure(
                program,
                requirement.symbol,
                "the boundary machine has no exact callable identity",
            )
        })?;
    let parameters = program.state_parameters(entry);
    let (parameter_types, result_type) =
        program
            .machine_definition_types(requirement)
            .ok_or_else(|| {
                projection_failure(
                    program,
                    requirement.symbol,
                    "the boundary machine has no complete declared type signature",
                )
            })?;
    let published_termination = requirement
        .termination_plan
        .interface
        .published()
        .ok_or_else(|| {
            projection_failure(
                program,
                requirement.symbol,
                "the boundary machine has no published termination interface",
            )
        })?;
    let package_identity = program.symbols.symbol_package_identity(requirement.symbol);
    let mut identities = ProviderIdentityTable::default();
    let requirement_identity_id = identities.intern(&requirement_identity);
    let termination_premises = service_progress_premises_for_parameters(
        program,
        published_termination,
        parameters,
        &mut identities,
    );
    let trait_name = if requirement.spelling.is_some() {
        requirement_identity_id
    } else {
        identities.intern(&requirement_path)
    };
    Ok(ProjectedServiceSurface {
        program,
        schema,
        argument_owner: requirement.symbol,
        requirements: vec![ServiceRequirementSource {
            declaring_trait: symbols::SymbolHandle::invalid(),
            symbol: requirement.symbol,
        }],
        declaration: Arc::new(ServiceSurface {
            trait_name,
            trait_package_identity: package_identity,
            receiver_applications: vec![service_surface::ServiceReceiverApplication {
                application: requirement_identity_id,
                trait_name,
                trait_package_identity: package_identity,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: vec![requirement_identity_id],
            }],
            methods: vec![ServiceMethod {
                completion: boundary_requirement_completion(program, requirement.symbol),
                name: method_name.to_owned(),
                requirement_owner: requirement_owner.to_owned(),
                requirement_owner_package_identity: package_identity,
                requirement_identity: requirement_identity_id,
                parameter_count: parameters.len(),
                declared_type_signature: service_surface::declared_type_signature(
                    parameter_types.iter(),
                    &result_type,
                )
                .map_err(|reason| projection_failure(program, requirement.symbol, reason))?,
                parameter_type_identities: parameters
                    .iter()
                    .map(|parameter| {
                        identities.intern(
                            &program.normalized_type_identity_text(parameter.type_reference),
                        )
                    })
                    .collect(),
                entry_claims: Vec::new(),
                has_result: entry.return_type.is_valid(),
                result_type_identity: entry
                    .return_type
                    .is_valid()
                    .then(|| {
                        identities.intern(&program.normalized_type_identity_text(entry.return_type))
                    })
                    .unwrap_or_default(),
                result_claims: Vec::new(),
                domain_memberships: super::memberships::ServiceMemberships::new(program)
                    .collect(entry.symbol, parameters, entry.contracts, None)
                    .map_err(|reason| projection_failure(program, requirement.symbol, reason))?,
                service_reach: service_reach_names(program, None, requirement.service_reach_row)
                    .map_err(|reason| projection_failure(program, requirement.symbol, reason))?,
                synchronous_invocations: machine_synchronous_invocations(program, requirement)
                    .ok_or_else(|| {
                        projection_failure(
                            program,
                            requirement.symbol,
                            "normal requirement lost its synchronous invocation roster",
                        )
                    })?,
                may_suspend: requirement.suspends,
                may_block: requirement.blocks,
                admitted_same_stack_bytes: requirement.admitted_same_stack_bytes,
                terminates_guarantee: published_termination.promises_termination(),
                termination_premises,
            }],
            identities,
        }),
    })
}

#[allow(clippy::too_many_arguments)]
fn collect_service_methods<'a>(
    program: &crate::source_state::TypedTrees,
    scope: &AppliedTraitScope<'_>,
    signatures: impl IntoIterator<Item = &'a crate::source_state::signature::StateSignature>,
    requirements: &mut Vec<ServiceRequirementSource>,
    methods: &mut Vec<ServiceMethod>,
    identities: &mut ProviderIdentityTable,
    memberships: &super::memberships::ServiceMemberships<'_>,
    region_projection: Option<
        &dyn Fn(
            crate::source_state::type_identity::identity_context::SignatureRegion,
        ) -> crate::source_state::type_identity::identity_context::SignatureRegion,
    >,
) -> Result<(), diagnostics::Diagnostic> {
    let trait_definition = scope.declaration;
    for signature in signatures {
        let requirement_identity = identities
            .intern(&program.trait_requirement_callable_identity_text(trait_definition, signature));
        if methods
            .iter()
            .any(|method| method.requirement_identity == requirement_identity)
        {
            continue;
        }
        let (parameter_types, result_type, _) = program
            .requirement_definition_types_with_region_projection(
                scope,
                signature,
                region_projection,
            )
            .ok_or_else(|| {
                projection_failure(
                    program,
                    signature.symbol,
                    "boundary method has no complete applied signature type identity",
                )
            })?;
        let parameters = program.state_signature_parameters(signature);
        requirements.push(ServiceRequirementSource {
            declaring_trait: trait_definition.symbol,
            symbol: signature.symbol,
        });
        methods.push(ServiceMethod {
            completion: boundary_requirement_completion(program, signature.symbol),
            name: signature.name.as_str().to_owned(),
            requirement_owner: program.trait_declaration_path(trait_definition),
            requirement_owner_package_identity: program
                .symbols
                .symbol_package_identity(trait_definition.symbol),
            requirement_identity,
            parameter_count: parameters.len(),
            declared_type_signature: service_surface::declared_type_signature(
                parameter_types.iter(),
                &result_type,
            )
            .map_err(|reason| projection_failure(program, signature.symbol, reason))?,
            parameter_type_identities: program
                .requirement_operand_type_identities(scope, signature)
                .into_iter()
                .map(|identity| {
                    identities.intern(&program.type_identity_text(identity).unwrap_or_default())
                })
                .collect(),
            entry_claims: service_entry_claims(program, scope, signature, identities),
            has_result: signature.return_type.is_valid(),
            result_type_identity: signature
                .return_type
                .is_valid()
                .then(|| {
                    identities.intern(
                        &program
                            .type_identity_text(scope.type_identity(program, signature.return_type))
                            .unwrap_or_default(),
                    )
                })
                .unwrap_or_default(),
            result_claims: service_result_claims(program, scope, signature),
            domain_memberships: memberships
                .collect(
                    signature.symbol,
                    parameters,
                    signature.contracts,
                    Some(scope),
                )
                .map_err(|reason| projection_failure(program, signature.symbol, reason))?,
            service_reach: service_reach_names(program, Some(scope), signature.service_reach_row)
                .map_err(|reason| {
                projection_failure(program, signature.symbol, reason)
            })?,
            synchronous_invocations: synchronous_invocations(program, scope, signature)
                .map_err(|reason| projection_failure(program, signature.symbol, reason))?,
            may_suspend: signature.suspends,
            may_block: signature.blocks,
            admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
            terminates_guarantee: signature.termination_guarantee.promises_termination(),
            termination_premises: service_progress_premises(program, signature, identities),
        });
    }
    Ok(())
}

fn service_progress_premises(
    program: &crate::source_state::TypedTrees,
    signature: &crate::source_state::signature::StateSignature,
    identities: &mut ProviderIdentityTable,
) -> Vec<ServiceProgressPremise> {
    service_progress_premises_for_parameters(
        program,
        &signature.termination_guarantee,
        program.state_signature_parameters(signature),
        identities,
    )
}

fn service_progress_premises_for_parameters(
    program: &crate::source_state::TypedTrees,
    guarantee: &source_declarations::TerminationGuarantee,
    parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
    identities: &mut ProviderIdentityTable,
) -> Vec<ServiceProgressPremise> {
    let source_declarations::TerminationGuarantee::Terminates { premises } = guarantee else {
        return Vec::new();
    };
    premises
        .iter()
        .map(|premise| {
            let position = crate::source_state::signature::state_parameter_position(
                parameters,
                premise.subject.root,
            )
            .expect("normalized public progress premise must be parameter-rooted");
            let subject = ServiceProgressSubject::Parameter(position);
            let profile = program
                .semantic_domains
                .name(premise.profile)
                .expect("normalized progress premise must name a registered profile")
                .to_owned();
            ServiceProgressPremise {
                profile,
                subject,
                subject_projections: premise
                    .subject
                    .projections
                    .iter()
                    .map(|symbol| program.symbols.display_path(*symbol, "::"))
                    .collect(),
                establishment_routes: service_progress_establishment_routes(
                    program,
                    premise.profile,
                    identities,
                ),
            }
        })
        .collect()
}

fn service_progress_establishment_routes(
    program: &crate::source_state::TypedTrees,
    profile: semantic_vocabulary::SemanticDomainId,
    identities: &mut ProviderIdentityTable,
) -> Vec<ServiceProgressEstablishmentRoute> {
    let domain = program
        .domain_definitions()
        .iter()
        .find(|domain| domain.semantic_id == profile)
        .expect("normalized progress premise must name one declared profile domain");
    debug_assert_eq!(
        domain.classification,
        Some(language_core::DomainClassification::ProgressProfile)
    );
    let routes_slice = match domain.issuance() {
        crate::source_state::domain::DomainIssuance::Only(routes) => routes,
        crate::source_state::domain::DomainIssuance::Unrestricted
        | crate::source_state::domain::DomainIssuance::Planned(_) => &[],
    };
    if routes_slice.is_empty() {
        return Vec::new();
    }
    let mut routes = routes_slice
        .iter()
        .filter(|route| {
            !matches!(
                route,
                source_declarations::DomainEstablishmentRoute::ExactMachine { .. }
            )
        })
        .map(|route| {
            let owner = program
                .trait_definition_by_symbol(route.source_symbol())
                .expect("normalized progress establishment route must name one trait owner");
            let requirement = program
                .trait_machine_signature_by_symbol(owner, route.requirement_symbol())
                .expect("normalized progress establishment route must name one requirement");
            let kind = match route {
                source_declarations::DomainEstablishmentRoute::CheckedRequirement { .. } => {
                    ServiceProgressEstablishmentRouteKind::CheckedRequirement
                }
                source_declarations::DomainEstablishmentRoute::BoundaryRequirement { .. } => {
                    ServiceProgressEstablishmentRouteKind::BoundaryRequirement
                }
                source_declarations::DomainEstablishmentRoute::ExactMachine { .. } => {
                    unreachable!("exact-machine routes are filtered above")
                }
            };
            ServiceProgressEstablishmentRoute {
                kind,
                requirement_identity: identities
                    .intern(&program.trait_requirement_callable_identity_text(owner, requirement)),
            }
        })
        .collect::<Vec<_>>();
    if routes.len() > 1
        && !routes.windows(2).all(|pair| {
            pair[0]
                .kind
                .cmp(&pair[1].kind)
                .then_with(|| {
                    identities
                        .text(pair[0].requirement_identity)
                        .cmp(identities.text(pair[1].requirement_identity))
                })
                .is_lt()
        })
    {
        routes.sort_by(|left, right| {
            left.kind.cmp(&right.kind).then_with(|| {
                identities
                    .text(left.requirement_identity)
                    .cmp(identities.text(right.requirement_identity))
            })
        });
        routes.dedup();
    }
    routes
}

fn service_entry_claims(
    program: &crate::source_state::TypedTrees,
    scope: &AppliedTraitScope<'_>,
    signature: &crate::source_state::signature::StateSignature,
    identities: &mut ProviderIdentityTable,
) -> Vec<ServiceEntryClaim> {
    let mut claims = Vec::new();
    for (parameter_index, parameter) in program
        .state_signature_parameters(signature)
        .iter()
        .enumerate()
    {
        let reference = scope.type_reference(program, parameter.type_reference);
        if reference.multiplicity(program) != language_core::Multiplicity::Linear {
            continue;
        }
        append_routed_entry_claims(
            program,
            reference,
            parameter_index,
            scope.declaration.symbol,
            signature.symbol,
            identities,
            &mut claims,
        );
    }
    if claims.len() > 1
        && !claims.windows(2).all(|pair| {
            pair[0]
                .parameter_index
                .cmp(&pair[1].parameter_index)
                .then_with(|| {
                    identities
                        .text(pair[0].carrier_identity)
                        .cmp(identities.text(pair[1].carrier_identity))
                })
                .then_with(|| pair[0].domain.cmp(&pair[1].domain))
                .is_lt()
        })
    {
        claims.sort_by(|left, right| {
            left.parameter_index
                .cmp(&right.parameter_index)
                .then_with(|| {
                    identities
                        .text(left.carrier_identity)
                        .cmp(identities.text(right.carrier_identity))
                })
                .then_with(|| left.domain.cmp(&right.domain))
        });
        claims.dedup_by(|left, right| {
            left.parameter_index == right.parameter_index
                && identities.text(left.carrier_identity) == identities.text(right.carrier_identity)
                && left.domain == right.domain
        });
    }
    claims
}

fn service_result_claims(
    program: &crate::source_state::TypedTrees,
    scope: &AppliedTraitScope<'_>,
    signature: &crate::source_state::signature::StateSignature,
) -> Vec<ServiceResultClaim> {
    let reference = scope.type_reference(program, signature.return_type);
    if !reference.reference.is_valid()
        || reference.multiplicity(program) != language_core::Multiplicity::Linear
    {
        return Vec::new();
    }
    let mut claims = Vec::new();
    append_bodyless_result_claims(
        program,
        reference,
        scope.declaration.symbol,
        signature.symbol,
        &mut claims,
    );
    if claims.len() > 1
        && !claims
            .windows(2)
            .all(|pair| pair[0].domain < pair[1].domain)
    {
        claims.sort_by(|left, right| left.domain.cmp(&right.domain));
        claims.dedup_by(|left, right| left.domain == right.domain);
    }
    claims
}

fn for_each_establishing_domain<'scope, Visitor>(
    program: &crate::source_state::TypedTrees,
    reference: AppliedTypeReference<'scope>,
    boundary_trait: symbols::SymbolHandle,
    requirement: symbols::SymbolHandle,
    visit: &mut Visitor,
) where
    Visitor: FnMut(AppliedTypeReference<'scope>, &DomainConstraint),
{
    use crate::source_state::types::{TypeConstraintNode, TypeReferenceNode};

    match program.type_reference_node(reference.reference) {
        TypeReferenceNode::Reference { referee, .. } => {
            for_each_establishing_domain(
                program,
                reference.child(program, *referee),
                boundary_trait,
                requirement,
                visit,
            );
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let subject = reference.child(program, *base_type);
            for_each_establishing_domain(program, subject, boundary_trait, requirement, visit);
            for constraint in program.type_reference_table.constraints(*constraints) {
                let TypeConstraintNode::Domain(domain) = constraint else {
                    continue;
                };
                if domain.symbol.is_valid() {
                    let authorizes =
                        |routes: &[source_declarations::DomainEstablishmentRoute]| {
                            routes.iter().any(|route| {
                            matches!(
                                route,
                                source_declarations::DomainEstablishmentRoute::BoundaryRequirement {
                                    boundary_trait: route_trait,
                                    requirement: route_requirement,
                                } if *route_trait == boundary_trait && *route_requirement == requirement
                            )
                        })
                        };
                    let established = match program
                        .domain_definition(domain.symbol)
                        .map(|definition| definition.issuance())
                    {
                        Some(crate::source_state::domain::DomainIssuance::Only(routes)) => {
                            authorizes(routes)
                        }
                        Some(
                            crate::source_state::domain::DomainIssuance::Unrestricted
                            | crate::source_state::domain::DomainIssuance::Planned(_),
                        ) => false,
                        None => authorizes(&domain.establishment_routes),
                    };
                    if established {
                        visit(subject, domain);
                    }
                }
            }
        }
        _ => {}
    }
}

fn domain_claim_name(
    program: &crate::source_state::TypedTrees,
    domain: &DomainConstraint,
) -> String {
    domain
        .semantic_id
        .is_valid()
        .then(|| program.semantic_domains.name(domain.semantic_id))
        .flatten()
        .unwrap_or_else(|| domain.name.as_str())
        .to_owned()
}

fn append_bodyless_result_claims(
    program: &crate::source_state::TypedTrees,
    reference: AppliedTypeReference<'_>,
    boundary_trait: symbols::SymbolHandle,
    requirement: symbols::SymbolHandle,
    claims: &mut Vec<ServiceResultClaim>,
) {
    for_each_establishing_domain(
        program,
        reference,
        boundary_trait,
        requirement,
        &mut |_, domain| {
            if domain.predicate_presence != language_core::DomainPredicatePresence::Absent {
                return;
            }
            claims.push(ServiceResultClaim {
                domain: domain_claim_name(program, domain),
                effective_carry: language_core::CarryPolicy::STRICT,
            });
        },
    );
}

fn append_routed_entry_claims(
    program: &crate::source_state::TypedTrees,
    reference: AppliedTypeReference<'_>,
    parameter_index: usize,
    boundary_trait: symbols::SymbolHandle,
    requirement: symbols::SymbolHandle,
    identities: &mut ProviderIdentityTable,
    claims: &mut Vec<ServiceEntryClaim>,
) {
    for_each_establishing_domain(
        program,
        reference,
        boundary_trait,
        requirement,
        &mut |subject, domain| {
            claims.push(ServiceEntryClaim {
                parameter_index,
                carrier_identity: identities.intern(
                    &program
                        .type_identity_text(subject.type_identity(program))
                        .unwrap_or_default(),
                ),
                domain: domain_claim_name(program, domain),
                predicate_presence: domain.predicate_presence,
                effective_carry: language_core::CarryPolicy::STRICT,
                authority_flow: ServiceEntryAuthorityFlow::Accepts,
            });
        },
    );
}

fn service_surface_name(
    program: &crate::source_state::TypedTrees,
    scope: &AppliedTraitScope<'_>,
) -> Option<String> {
    if scope.declaration.type_parameters.is_empty()
        && scope.declaration.lifetime_parameters.is_empty()
    {
        Some(program.trait_declaration_path(scope.declaration))
    } else {
        program.type_identity_text(scope.canonical_service_application_identity(program)?)
    }
}

/// The services a generic requirement instance's declared row names at the
/// instance's own method arguments: `forward::<Word, Other>` reaches
/// `Identity<Word>` where its template declares `Identity<Value>`.
/// Returns the declared names, over the method's own parameters, and the
/// names at the instance's arguments. `None` for an instance of a
/// requirement with no method parameters.
pub fn closed_requirement_service_reach_names(
    program: &crate::source_state::TypedTrees,
    instance: symbols::SymbolHandle,
) -> Option<Result<(Vec<String>, Vec<String>), &'static str>> {
    use crate::source_state::static_applications::StaticMachineBindingValue;
    let application = program.closed_requirement_application(instance)?;
    if application.local_arguments.is_empty() {
        return None;
    }
    Some((|| {
        let (_, template) = program
            .trait_machine_signature(application.template)
            .ok_or("a requirement instance lost its exact template")?;
        let receiver = application
            .trait_scope
            .scope(program)
            .ok_or("a requirement instance lost its declaring application")?;
        // As an enclosing invocation frame does: logical evidence and
        // runtime values supply no type a reach row can name.
        let arguments = program
            .static_machine_application_bindings(application.application)
            .iter()
            .filter_map(|binding| {
                let reference = match &binding.value {
                    StaticMachineBindingValue::Type(reference)
                    | StaticMachineBindingValue::Const(reference) => *reference,
                    StaticMachineBindingValue::Machine(argument)
                    | StaticMachineBindingValue::Conformance(argument) => argument.type_reference,
                    StaticMachineBindingValue::Proof(_)
                    | StaticMachineBindingValue::RuntimeValue { .. } => return None,
                };
                reference
                    .is_valid()
                    .then_some((binding.parameter, reference))
            })
            .collect::<Vec<_>>();
        let lexical_owner = program
            .static_machine_application(application.application)
            .lexical_owner;
        let declared = service_reach_names(program, Some(&receiver), template.service_reach_row)?;
        let receiver = receiver
            .under_invocation(
                program,
                application.template,
                lexical_owner,
                &arguments,
                &[],
            )
            .ok_or("a requirement instance's method arguments do not apply")?;
        let applied = service_reach_names(program, Some(&receiver), template.service_reach_row)?;
        Ok((declared, applied))
    })())
}

fn service_reach_names<'program>(
    program: &'program crate::source_state::TypedTrees,
    receiver: Option<&AppliedTraitScope<'program>>,
    row: semantic_vocabulary::ServiceReachRowId,
) -> Result<Vec<String>, &'static str> {
    let services = program.service_reach_rows.services(row);
    if services.is_empty() {
        return Ok(Vec::new());
    }
    let mut names = Vec::with_capacity(services.len());
    for &id in services {
        program
            .service_effect_scope(id, receiver)?
            .try_visit(program, &mut |parent| {
                if parent.declaration.is_boundary {
                    names.push(
                        service_surface_name(program, parent)
                            .ok_or("effect has no exact service identity")?,
                    );
                }
                Ok(())
            })?;
    }
    if names.len() > 1 && !names.windows(2).all(|pair| pair[0] < pair[1]) {
        names.sort_unstable();
        names.dedup();
    }
    Ok(names)
}

fn synchronous_invocations<'program>(
    program: &'program crate::source_state::TypedTrees,
    receiver: &AppliedTraitScope<'program>,
    signature: &crate::source_state::signature::StateSignature,
) -> Result<Vec<ServiceSynchronousInvocation>, String> {
    invocation_entries(
        program,
        crate::source_state::invocations::declared_signature_invocations(program, signature)?,
        program.state_signature_parameters(signature),
        Some(receiver),
    )
    .ok_or_else(|| "an invoked target has no exact service or parameter identity".into())
}

fn machine_synchronous_invocations(
    program: &crate::source_state::TypedTrees,
    machine: &crate::source_state::machine::Machine,
) -> Option<Vec<ServiceSynchronousInvocation>> {
    let entry = program.machine_states(machine).first()?;
    invocation_entries(
        program,
        crate::source_state::invocations::declared_machine_invocations(program, machine).ok()?,
        program.state_parameters(entry),
        None,
    )
}

fn invocation_entries<'program>(
    program: &'program crate::source_state::TypedTrees,
    targets: Vec<InvocationTarget>,
    parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
    receiver: Option<&AppliedTraitScope<'program>>,
) -> Option<Vec<ServiceSynchronousInvocation>> {
    if targets.is_empty() {
        return Some(Vec::new());
    }
    let mut relevant: Option<Vec<_>> = None;
    let mut entries = Vec::with_capacity(targets.len());
    for target in targets {
        match target {
            InvocationTarget::Parameter(position) => {
                let relevant = relevant.get_or_insert_with(|| {
                    parameters
                        .iter()
                        .filter(|formal| {
                            formal.relevance == language_core::BindingRelevance::Relevant
                        })
                        .collect()
                });
                let formal = relevant.get(position as usize)?;
                if let Some(fields) =
                    program.finite_family_record_fields_of_type(formal.type_reference)
                {
                    for field in fields {
                        entries.push(ServiceSynchronousInvocation::ProjectedParameter {
                            parameter: position,
                            path: vec![semantic_vocabulary::InvocationPathSegment::Field(
                                field.as_str().to_owned(),
                            )],
                        });
                    }
                } else {
                    entries.push(ServiceSynchronousInvocation::Parameter(position));
                }
            }
            InvocationTarget::AppliedService(id) => {
                let scope = program.service_effect_scope(id, receiver).ok()?;
                entries.push(ServiceSynchronousInvocation::Service(service_surface_name(
                    program, &scope,
                )?));
            }
            InvocationTarget::Service(symbol) => {
                let definition = program.trait_definition_by_symbol(symbol)?;
                entries.push(ServiceSynchronousInvocation::Service(
                    program.trait_declaration_path(definition),
                ));
            }
        }
    }
    if entries.len() > 1 && !entries.windows(2).all(|pair| pair[0] < pair[1]) {
        entries.sort_unstable();
        entries.dedup();
    }
    Some(entries)
}
