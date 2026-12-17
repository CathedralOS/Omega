//! Keeps, for review, the contracts of the declarations the package judgment
//! accepted. Build keeps its own invocation judgment; public functions and
//! requirements borrow Product's accepted module. Neither may infer a body for
//! a declaration supplied elsewhere.

use super::super::declarations::unavailable;
use super::super::input::PolicySource;
use super::super::services::{self, ReviewedService, reviewed_service, reviewed_services};
use diagnostics::Diagnostic;
use review_evidence::record::PackageReviewServiceIdentity;
use review_evidence::record::{
    PackagePolicyCallable, PackagePolicyCallableConformance, PackagePolicyCallableRole,
    PackagePolicyCrash, PackagePolicyCrashGuard, PackagePolicyCrashRoute,
    PackagePolicyInferredCrash, PackagePolicyMutation, PackagePolicyServiceReachDependency,
    PackagePolicyTargetContext, PackagePolicyTermination, PackageReviewCallableSupply,
    PackageReviewCheckedServiceReach, PackageReviewCrashCause, PackageReviewCrashInterface,
    PackageReviewNominalIdentity, PackageReviewNominalOwner,
    PackageReviewSemanticDependencyExposure, PackageReviewSignatureParameter,
    PackageReviewSynchronousInvocation, PackageReviewTypeIdentity,
    PackageReviewWriteFrameCompleteness,
};
use semantic_vocabulary::{MachineId, PackageKeyIdentity, ServiceId, TargetMachineCallable};
use terminal_psi::{CrashRouteGuard, MachineContract, TerminalModule};

pub(in crate::planning::package_review) fn exposes_machine_interface(
    machine: &source_compiler::representations::source_state::machine::Machine,
) -> bool {
    use source_compiler::representations::declaration_selection::AuthoredDeclarationSelectionExposure;
    machine.interface_exposure == AuthoredDeclarationSelectionExposure::PublicInterface
}

pub(in crate::planning::package_review) fn callable_role_from_supply(
    supply_mode: source_declarations::MachineSupplyMode,
    exposes_public_interface: bool,
) -> Result<(PackagePolicyCallableRole, PackageReviewCallableSupply), Vec<Diagnostic>> {
    let role = match supply_mode {
        source_declarations::MachineSupplyMode::CheckedBody => (
            PackagePolicyCallableRole::Public,
            PackageReviewCallableSupply::CheckedBody,
        ),
        source_declarations::MachineSupplyMode::Requirement => (
            PackagePolicyCallableRole::Public,
            PackageReviewCallableSupply::Requirement,
        ),
        source_declarations::MachineSupplyMode::TopLevelRequirement => (
            PackagePolicyCallableRole::Boundary,
            PackageReviewCallableSupply::TopLevelRequirement,
        ),
        // An admission claim is an axiom the package states until a
        // consumer grants it (contracts.md, "Axioms and receiving
        // policy"): a public claim is part of the boundary, and a
        // private one is the package's own assumption.
        source_declarations::MachineSupplyMode::AdmissionClaim => (
            if exposes_public_interface {
                PackagePolicyCallableRole::Boundary
            } else {
                PackagePolicyCallableRole::PrivateAssumption
            },
            PackageReviewCallableSupply::AdmissionClaim,
        ),
        _ => return Err(unavailable("this callable's supply and authority contract")),
    };
    Ok(role)
}

fn callable_role(
    declaration: &source_compiler::representations::source_state::machine::Machine,
) -> Result<(PackagePolicyCallableRole, PackageReviewCallableSupply), Vec<Diagnostic>> {
    callable_role_from_supply(
        declaration.supply_mode,
        exposes_machine_interface(declaration),
    )
}

struct CallableInventory<'a> {
    source: &'a source_compiler::representations::source_state::TypedTrees,
    module: &'a TerminalModule,
    exact_sources: &'a [(source_text::SourceId, [u8; 32])],
    service_names: &'a [ReviewedService],
    rigid_value_parameters: usize,
}

impl PolicySource<'_> {
    pub(in crate::planning::package_review) fn build_callables(
        &self,
        package: PackageKeyIdentity,
        product: &[PackagePolicyCallable],
    ) -> Result<Vec<PackagePolicyCallable>, Vec<Diagnostic>> {
        let Some(selected) = &self.build().executed_entry else {
            return Err(unavailable(
                "the checked Build declarations without an executed entry",
            ));
        };
        let symbol = selected.rejoin(self.typed())?;
        let (module, entry) = super::super::preparations::checked_program(self.build(), selected)?;
        let identity = self.nominal(symbol)?;
        if identity.owner != PackageReviewNominalOwner::Package(package) {
            return Err(unavailable(
                "a selected Build owned by the reviewed package",
            ));
        }
        validate_body_effect_inventory(module, |_| false)?;
        let names = services::identities(
            self.typed(),
            module,
            self.sources().exact_toolchain_sources(),
            source_provenance::DependencyScope::Build,
        )?;
        let inventory = CallableInventory {
            source: self.typed(),
            module,
            exact_sources: self.sources().exact_toolchain_sources(),
            service_names: &names,
            rigid_value_parameters: 0,
        };
        let mut rows = vec![self.callable(
            &inventory,
            symbol,
            identity,
            PackagePolicyCallableRole::Build,
            PackageReviewCallableSupply::CheckedBody,
            Some(entry),
        )?];
        for declaration in self.typed().machines() {
            if declaration.symbol == symbol
                || (!declaration.is_public && declaration.supplies_checked_body())
                || !self.owns_in_scope(
                    declaration.symbol,
                    package,
                    source_provenance::DependencyScope::Build,
                )?
            {
                continue;
            }
            if self
                .typed()
                .machine_instantiation(declaration.symbol)
                .map_err(|_| unavailable("a Build callable's authenticated generic application"))?
                .is_some()
            {
                continue;
            }
            let (role, supply) = callable_role(declaration)?;
            let body =
                if declaration.supplies_checked_body() {
                    let mut bodies = self.build().accepted_build_bodies.iter().filter(
                        |(retained, _)| {
                            source_compiler::representations::source_symbols::rejoin_declaration(
                                retained,
                                &self.typed().symbols,
                                [declaration.symbol],
                            )
                            .is_ok()
                        },
                    );
                    match (bodies.next(), bodies.next()) {
                        (Some((_, body)), None) => Some(*body),
                        (None, None)
                            if self.product_only_helper(declaration.symbol, symbol, product)? =>
                        {
                            continue;
                        }
                        _ => {
                            return Err(unavailable(format!(
                                "one checked Build body for `{}`",
                                declaration.symbol_spelling(),
                            )));
                        }
                    }
                } else {
                    None
                };
            rows.push(self.callable(
                &inventory,
                declaration.symbol,
                self.nominal(declaration.symbol)?,
                role,
                supply,
                body,
            )?);
        }
        Ok(rows)
    }

    // Build checks its whole entry file but only the demanded declarations of
    // imported files. A sibling outside that invocation is still reviewed in
    // Product. Do not infer a Build body or its effects from the Product row.
    fn product_only_helper(
        &self,
        symbol: symbols::SymbolHandle,
        entry: symbols::SymbolHandle,
        product: &[PackagePolicyCallable],
    ) -> Result<bool, Vec<Diagnostic>> {
        let symbols = &self.typed().symbols;
        let source_span = |symbol| {
            symbols
                .symbol_source_span(symbol)
                .ok_or_else(|| unavailable("an authored Build source coordinate"))
        };
        let span = source_span(symbol)?;
        if span.source_id == source_span(entry)?.source_id {
            return Ok(false);
        }
        let file = symbols
            .source_file(span)
            .ok_or_else(|| unavailable("a Build helper's source custody"))?;
        if !self
            .build()
            .accepted_build_bodies
            .iter()
            .any(|(retained, _)| file.continues_capture_of(retained.source()))
        {
            return Ok(false);
        }
        let identity = self.nominal(symbol)?;
        let Ok(index) = product.binary_search_by(|row| row.identity.cmp(&identity)) else {
            return Ok(false);
        };
        let row = &product[index];
        if row.role != PackagePolicyCallableRole::Public
            || row.supply != PackageReviewCallableSupply::CheckedBody
        {
            return Ok(false);
        }
        // Match the authored occurrence as well as its nominal identity. A
        // generated file at the same logical path may hold different source.
        let mut matches = self
            .accepted()
            .closure()
            .elaboration()
            .machines
            .iter()
            .filter(|(_, original)| {
                let Some(other) = symbols.symbol_source_span(**original) else {
                    return false;
                };
                span.span == other.span
                    && symbols
                        .source_file(other)
                        .is_some_and(|other| super::declarations::same_product_source(file, other))
            });
        Ok(matches.next().is_some() && matches.next().is_none())
    }

    pub(super) fn checked_mathematical_body(&self, symbol: symbols::SymbolHandle) -> bool {
        let key = super::super::providers::symbol_key;
        self.accepted()
            .mathematical_bodies()
            .binary_search_by_key(&key(symbol), |candidate| key(*candidate))
            .is_ok()
    }

    pub(in crate::planning::package_review) fn callables(
        &self,
        package: PackageKeyIdentity,
        service_names: &[ReviewedService],
        provider_bodies: &[MachineId],
    ) -> Result<Vec<PackagePolicyCallable>, Vec<Diagnostic>> {
        let mut rows = Vec::new();
        let accepted = self.accepted();
        let exact_sources = self.sources().exact_toolchain_sources();
        let inventory = CallableInventory {
            module: accepted.module(),
            source: accepted.source(),
            exact_sources,
            service_names,
            rigid_value_parameters: 0,
        };
        let mut reviewed_bodies = provider_bodies.to_vec();
        let mut bodies: Vec<_> = accepted
            .closure()
            .elaboration()
            .machines
            .iter()
            .map(|(entry, original)| (*original, entry))
            .collect();
        let key = |symbol: symbols::SymbolHandle| (symbol.arena_index(), symbol.generation());
        bodies.sort_unstable_by_key(|(original, _)| key(*original));
        for declaration in self.typed().machines() {
            if !self.owns(declaration.symbol, package)? {
                continue;
            }
            let target_key = key(declaration.symbol);
            let first = first_sorted_index_by(&bodies, |(original, _)| key(*original) < target_key);
            let end = first
                + first_sorted_index_by(&bodies[first..], |(original, _)| {
                    key(*original) <= target_key
                });
            let private_body =
                !exposes_machine_interface(declaration) && declaration.supplies_checked_body();
            // Public laws may name private mathematical functions. Keep their
            // checked signatures under the private role, never as public APIs.
            let mathematical_body =
                first == end && self.checked_mathematical_body(declaration.symbol);
            if private_body
                && !mathematical_body
                && !bodies[first..end].iter().any(|&(_, machine)| {
                    !contains_sorted(provider_bodies, &machine)
                        && inventory
                            .module
                            .unoptimized_machine_behavior(machine)
                            .is_some_and(|body| instruction_services(body).next().is_some())
                })
            {
                continue;
            }
            // A domain's content projection is read into the laws over that
            // domain and never lowered as a body of its own; the domain's
            // review carries it.
            if self
                .typed()
                .domain_definition(declaration.attached_domain_symbol)
                .is_some_and(|domain| domain.content_projections.contains(&declaration.symbol))
            {
                continue;
            }
            if self
                .typed()
                .machine_instantiation(declaration.symbol)
                .map_err(|_| unavailable("a callable's authenticated generic application"))?
                .is_some()
            {
                // The public declaration is reviewed once. A closed use cannot
                // replace the check of its template under arbitrary arguments.
                continue;
            }
            let (mut role, supply) = callable_role(declaration)?;
            if private_body {
                role = PackagePolicyCallableRole::PrivateChecked;
            }
            let identity = self.nominal(declaration.symbol)?;
            let generic = self
                .generic_callable(declaration.symbol, &identity)
                .map_err(|mut findings| {
                    let mut context = Diagnostic::note(format!(
                        "while reviewing public generic `{}`",
                        identity.path
                    ));
                    context.source_span = self
                        .typed()
                        .symbols
                        .symbol_provenance_source_span(declaration.symbol);
                    findings.push(context);
                    findings
                })?;
            if let Some(generic) = generic {
                rows.push(generic);
                continue;
            }
            let body = if declaration.supplies_checked_body() {
                if mathematical_body {
                    rows.push(self.mathematical_callable(
                        &inventory,
                        declaration.symbol,
                        identity,
                        role,
                        supply,
                    )?);
                    continue;
                }
                let [(original, entry)] = &bodies[first..end] else {
                    let mut diagnostic = Diagnostic::error(format!(
                        "package review expected one checked body for public callable `{}`, found {}",
                        identity.path,
                        end - first,
                    )).with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid);
                    diagnostic.source_span = self
                        .typed()
                        .symbols
                        .symbol_provenance_source_span(declaration.symbol);
                    return Err(vec![diagnostic]);
                };
                debug_assert_eq!(*original, declaration.symbol);
                Some(*entry)
            } else {
                None
            };
            reviewed_bodies.extend(body);
            rows.push(self.callable(
                &inventory,
                declaration.symbol,
                identity,
                role,
                supply,
                body,
            )?);
        }
        reviewed_bodies.sort_unstable();
        validate_body_effect_inventory(inventory.module, |id| {
            contains_sorted(&reviewed_bodies, &id)
        })?;
        rows.sort_by(|a, b| a.identity.cmp(&b.identity));
        Ok(rows)
    }

    fn generic_callable(
        &self,
        declaration: symbols::SymbolHandle,
        identity: &PackageReviewNominalIdentity,
    ) -> Result<Option<PackagePolicyCallable>, Vec<Diagnostic>> {
        let exact_sources = self.sources().exact_toolchain_sources();
        let mut reviewed = None;
        for form in self.accepted().generic_callable_forms(declaration) {
            let module = form.module();
            let Some(TargetMachineCallable::Machine(entry)) = module.entry else {
                return Err(unavailable("the generic declaration's checked entry"));
            };
            if form.entry_owner != Some(declaration) {
                return Err(unavailable("the generic check form's exact source owner"));
            }
            validate_body_effect_inventory(module, |id| id == entry)?;
            let services = services::identities(
                self.typed(),
                module,
                exact_sources,
                source_provenance::DependencyScope::Product,
            )?;
            let rigid_value_parameters = form
                .entry_value_parameters
                .ok_or_else(|| unavailable("the generic callable's checked value telescope"))?;
            let mut row = self.callable(
                &CallableInventory {
                    source: self.typed(),
                    module,
                    exact_sources,
                    service_names: &services,
                    rigid_value_parameters,
                },
                declaration,
                identity.clone(),
                PackagePolicyCallableRole::Public,
                PackageReviewCallableSupply::CheckedBody,
                Some(entry),
            )?;
            if let Some(reach) = form.entry_reach.as_ref().map_err(unavailable)? {
                let mut members = Vec::with_capacity(reach.members.len());
                for member in &reach.members {
                    members.push(review_evidence::record::PackagePolicyReachMember {
                        parameter: member.parameter,
                        declaring_trait: self.nominal(member.declaring_trait)?,
                        trait_application: PackageReviewTypeIdentity {
                            canonical: member.trait_application.clone(),
                        },
                        requirement: self.nominal(member.requirement)?,
                        arguments: member
                            .arguments
                            .iter()
                            .map(|canonical| PackageReviewTypeIdentity {
                                canonical: canonical.clone(),
                            })
                            .collect(),
                    });
                }
                members.sort_unstable();
                members.dedup();
                row.service_reach_dependency.concrete =
                    reviewed_services(&services, &reach.concrete)?;
                row.service_reach_dependency
                    .parameters
                    .clone_from(&reach.parameters);
                row.service_reach_dependency.members = members;
            }
            if reviewed.as_ref().is_some_and(|known| *known != row) {
                return Err(unavailable(
                    "the generic callable's differing static alternatives",
                ));
            }
            reviewed = Some(row);
        }
        Ok(reviewed)
    }

    fn callable_conformances(
        &self,
        source: &source_compiler::representations::source_state::TypedTrees,
        declaration: &source_compiler::representations::source_state::machine::Machine,
    ) -> Result<Vec<PackagePolicyCallableConformance>, Vec<Diagnostic>> {
        let mut rows = Vec::new();
        for edge in source.machine_trait_conformances(declaration) {
            let trait_definition = source
                .trait_definition_by_symbol(edge.symbol)
                .ok_or_else(|| unavailable("a callable realization outside a trait"))?;
            if edge.external_binding.is_some()
                || edge.external_binding_source_span.is_some()
                || edge.via_expression.is_valid()
                || source
                    .trait_machine_signature_by_symbol(trait_definition, edge.requirement_symbol)
                    .is_none()
            {
                return Err(unavailable(
                    "the callable's exact trait requirement realization",
                ));
            }
            self.require_declaration_dependencies(
                declaration.symbol,
                || [edge.symbol],
                PackageReviewSemanticDependencyExposure::PublicInterface,
            )?;
            let arguments = source
                .type_reference_handles(edge.arguments)
                .iter()
                .map(|argument| self.declared_type(declaration.symbol, *argument))
                .collect::<Result<_, _>>()?;
            rows.push(PackagePolicyCallableConformance::new(
                self.nominal(edge.symbol)?,
                self.nominal(edge.requirement_symbol)?,
                edge.trait_lifetime_arguments.clone(),
                arguments,
                edge.alias.as_ref().map(|alias| alias.as_str().to_owned()),
            ));
        }
        rows.sort_unstable();
        rows.dedup();
        Ok(rows)
    }

    fn callable(
        &self,
        inventory: &CallableInventory<'_>,
        original: symbols::SymbolHandle,
        identity: PackageReviewNominalIdentity,
        role: PackagePolicyCallableRole,
        supply: PackageReviewCallableSupply,
        body: Option<MachineId>,
    ) -> Result<PackagePolicyCallable, Vec<Diagnostic>> {
        let module = inventory.module;
        let exact_sources = inventory.exact_sources;
        let service_names = inventory.service_names;
        let source = inventory.source;
        let declaration = source
            .machine(original)
            .ok_or_else(|| unavailable("the callable's approved source machine"))?;
        if body.is_none() && !declaration.satisfies.is_empty() {
            return Err(unavailable(
                "a callable conformance realization without a checked body",
            ));
        }
        let target_context = PackagePolicyTargetContext::TargetIndependent;
        let state = source
            .machine_states(declaration)
            .first()
            .ok_or_else(|| unavailable("the callable's source entry signature"))?;
        let body = body
            .map(|entry| {
                module
                    .machine(entry)
                    .ok_or_else(|| unavailable("the accepted callable body"))
            })
            .transpose()?;
        let header = match body {
            Some(body) => &body.contract,
            None => {
                let exact = source
                    .exact_owner_nominal_identity(
                        original,
                        self.sources().exact_toolchain_sources(),
                    )
                    .and_then(|identity| source.type_identity_text(identity))
                    .ok_or_else(|| unavailable("a bodyless callable's exact identity"))?;
                let mut matching = module
                    .execution
                    .declaration_contracts
                    .iter()
                    .filter(|header| {
                        header.declaration.as_ref().is_some_and(|declaration| {
                            module.identities.text(declaration.machine.identity())
                                == Some(exact.as_str())
                        })
                    });
                let Some(header) = matching.next() else {
                    // A claim over mathematical data is stated by the
                    // mathematical signature as an assumed law, so no
                    // runtime contract carries it.
                    if supply == PackageReviewCallableSupply::AdmissionClaim {
                        return self
                            .mathematical_callable(inventory, original, identity, role, supply);
                    }
                    return Err(unavailable("the accepted bodyless contract"));
                };
                if matching.next().is_some() {
                    return Err(unavailable("an unambiguous bodyless contract application"));
                }
                header
            }
        };
        let hidden = header
            .parameter_order
            .get(source.state_parameters(state).len()..);
        if !hidden.is_some_and(|parameters| {
            parameters.len() == inventory.rigid_value_parameters
                && parameters
                    .iter()
                    .all(|kind| *kind == terminal_psi::BoundaryParameterKind::Scalar)
        }) {
            return Err(unavailable(
                "the callable's complete checked parameter/contract clauses",
            ));
        }
        let contracts = if role == PackagePolicyCallableRole::Build {
            if !header.requires.is_empty()
                || !header.source_checked_requires.is_empty()
                || !header.ensures.is_empty()
                || !header.outcome_specific_ensures.is_empty()
            {
                return Err(unavailable("Build's complete checked clauses"));
            }
            Vec::new()
        } else {
            self.callable_contracts(declaration, state)?
        };
        let source_parameters = source.state_parameters(state);
        let (parameter_types, result_type, elided_lifetimes) = if role
            == PackagePolicyCallableRole::Build
        {
            let type_identity = |reference| {
                source
                    .exact_owner_type_identity(
                        source_compiler::representations::source_state::type_identity::ExactOwnerTypeIdentityRequest {
                            lifetime_scope: None,
                            type_reference: reference,
                            binders: &[],
                            substitutions: &[],
                            exact_toolchain_sources: exact_sources,
                        },
                    )
                    .and_then(|identity| source.type_identity_text(identity))
                    .filter(|identity| !identity.is_empty())
                    .ok_or_else(|| unavailable("an exact callable signature type"))
            };
            let parameters = source_parameters
                .iter()
                .map(|parameter| type_identity(parameter.type_reference))
                .collect::<Result<Vec<_>, _>>()?;
            let result = state
                .return_type
                .is_valid()
                .then(|| type_identity(state.return_type))
                .transpose()?;
            (parameters, result, 0)
        } else {
            for reference in source_parameters
                .iter()
                .map(|parameter| parameter.type_reference)
                .chain(state.return_type.is_valid().then_some(state.return_type))
            {
                self.require_type_dependencies(
                    original,
                    reference,
                    PackageReviewSemanticDependencyExposure::PublicInterface,
                )?;
            }
            let (parameters, result, elided) = source
                .exact_machine_definition_types(declaration, exact_sources)
                .ok_or_else(|| unavailable("the callable's complete declared signature"))?;
            (
                parameters,
                state.return_type.is_valid().then_some(result),
                elided,
            )
        };
        let parameters = source_parameters
            .iter()
            .zip(parameter_types)
            .map(|(parameter, canonical)| PackageReviewSignatureParameter {
                name: parameter.name.as_str().to_owned(),
                type_identity: PackageReviewTypeIdentity { canonical },
                is_const: parameter.is_const,
                is_mutable: parameter.is_mutable,
            })
            .collect();
        let ([reach, entries], [checked_may_suspend, checked_may_block]) = match body {
            Some(body) => {
                let original = module
                    .unoptimized_machine_behavior(body.id)
                    .ok_or_else(|| {
                        unavailable("the callable's original checked behavior inventory")
                    })?;
                body_effects(module, body, original)?
            }
            None => ([Vec::new(), Vec::new()], [false; 2]),
        };
        let realized_reach = reviewed_services(service_names, &reach)?;
        let realized_entries = reviewed_services(service_names, &entries)?
            .into_iter()
            .map(PackageReviewSynchronousInvocation::Service)
            .collect();
        let declared_service_reach = header
            .declared_service_reach
            .as_deref()
            .map(|row| reviewed_services(service_names, row))
            .transpose()?;
        let declared_synchronous_invocations = header
            .declared_synchronous_entries
            .as_deref()
            .map(|row| {
                reviewed_services(service_names, row).map(|row| {
                    row.into_iter()
                        .map(PackageReviewSynchronousInvocation::Service)
                        .collect()
                })
            })
            .transpose()?;
        let mutation = mutation(module, header)?;
        let declared_termination = declaration
            .termination_plan
            .interface
            .published()
            .map(|guarantee| match guarantee {
                source_declarations::TerminationGuarantee::NoGuarantee => {
                    Ok(PackagePolicyTermination::NoGuarantee)
                }
                source_declarations::TerminationGuarantee::Terminates { premises }
                    if premises.is_empty() =>
                {
                    Ok(PackagePolicyTermination::Terminates {
                        premises: Vec::new(),
                    })
                }
                _ => Err(unavailable("the callable's progress premises")),
            })
            .transpose()?;
        Ok(PackagePolicyCallable {
            target_context,
            role,
            identity,
            supply,
            spelling: declaration.spelling,
            lifetime_parameter_count: declaration
                .lifetime_parameters
                .len()
                .checked_add(elided_lifetimes)
                .ok_or_else(|| unavailable("a representable callable lifetime telescope"))?,
            type_parameters: self.type_parameters(original)?,
            conformance_bounds: self.conformance_bounds(
                original,
                &declaration.lifetime_parameters,
                &declaration.conformance_bounds,
            )?,
            parameters,
            native_callback_parameters: Vec::new(),
            return_type: result_type.map(|canonical| PackageReviewTypeIdentity { canonical }),
            conformances: self.callable_conformances(source, declaration)?,
            operator_realizations: Vec::new(),
            requirement_realizations: Vec::new(),
            contracts,
            declared_service_reach,
            service_reach_dependency: PackagePolicyServiceReachDependency {
                concrete: if body.is_some() {
                    realized_reach.clone()
                } else {
                    reviewed_services(service_names, &header.published_service_ceiling)?
                },
                parameters: Vec::new(),
                members: Vec::new(),
            },
            checked_service_reach: if body.is_some() {
                PackageReviewCheckedServiceReach::CheckedBody {
                    realized: realized_reach.clone(),
                    concrete: realized_reach,
                }
            } else {
                PackageReviewCheckedServiceReach::NoCheckedBody
            },
            unresolved_installation_reaches: Vec::new(),
            declared_synchronous_invocations: if role == PackagePolicyCallableRole::Build {
                declared_synchronous_invocations
            } else {
                Some(
                    reviewed_services(service_names, &header.published_synchronous_entries)?
                        .into_iter()
                        .map(PackageReviewSynchronousInvocation::Service)
                        .collect(),
                )
            },
            realized_synchronous_invocations: realized_entries,
            capability_flows: Vec::new(),
            reachable_capability_flows: Vec::new(),
            checked_may_suspend,
            checked_may_block,
            declared_may_suspend: if role == PackagePolicyCallableRole::Build {
                header.declared_suspension
            } else {
                Some(header.published_may_suspend)
            },
            declared_may_block: if role == PackagePolicyCallableRole::Build {
                header.declared_blocking
            } else {
                Some(header.published_may_block)
            },
            declared_termination,
            checked_termination: match header.termination {
                semantic_vocabulary::Termination::NoGuarantee => {
                    PackagePolicyTermination::NoGuarantee
                }
                semantic_vocabulary::Termination::Terminates => {
                    PackagePolicyTermination::Terminates {
                        premises: Vec::new(),
                    }
                }
            },
            checked_crash: crashes(header, || {
                let typed = self.typed();
                self.signature_crash_routes(
                    typed
                        .machine_contracts(declaration)
                        .iter()
                        .chain(typed.state_contracts(state)),
                    super::super::contracts::ContractScope {
                        owner: state.symbol,
                        subject: None,
                        parameters: typed.state_parameters(state).into(),
                        statics: typed.machine_type_parameters(declaration),
                        result: None,
                    },
                )
            })?,
            mutation,
        })
    }
    fn callable_contracts(
        &self,
        declaration: &source_compiler::representations::source_state::machine::Machine,
        state: &source_compiler::representations::source_state::state::State,
    ) -> Result<Vec<review_evidence::record::PackageReviewCallableContract>, Vec<Diagnostic>> {
        let typed = self.typed();
        self.signature_contracts(
            typed
                .machine_contracts(declaration)
                .iter()
                .chain(typed.state_contracts(state)),
            super::super::contracts::ContractScope {
                owner: state.symbol,
                subject: None,
                parameters: typed.state_parameters(state).into(),
                statics: typed.machine_type_parameters(declaration),
                result: None,
            },
            state.return_type,
        )
    }

    pub(in crate::planning::package_review) fn signature_contracts<'clause>(
        &self,
        clauses: impl IntoIterator<
            Item = &'clause source_compiler::representations::source_state::signature::SignatureContract,
        >,
        scope: super::super::contracts::ContractScope<'_>,
        return_type: source_compiler::representations::source_state::types::TypeReferenceHandle,
    ) -> Result<Vec<review_evidence::record::PackageReviewCallableContract>, Vec<Diagnostic>> {
        use review_evidence::record::{
            PackageReviewCallableContract, PackageReviewContractKind,
            PackageReviewResultCaseIdentity,
        };
        use source_compiler::representations::source_state::signature::SignatureContractKind;
        let typed = self.typed();
        let mut rows = Vec::new();
        for clause in clauses {
            let (kind, result_case) = match clause.kind {
                SignatureContractKind::Requires => (PackageReviewContractKind::Requires, None),
                SignatureContractKind::Ensures => (PackageReviewContractKind::Ensures, None),
                SignatureContractKind::EnsuresForResultCase {
                    result_data,
                    result_case,
                } => (
                    PackageReviewContractKind::Ensures,
                    Some(PackageReviewResultCaseIdentity {
                        result_data: self.nominal(result_data)?,
                        result_case: self.nominal(result_case)?,
                    }),
                ),
                SignatureContractKind::Crashes { .. } => continue,
            };
            let scope = super::super::contracts::ContractScope {
                result: (kind == PackageReviewContractKind::Ensures).then_some(return_type),
                ..scope
            };
            let facts = typed
                .proof_facts
                .span(clause.facts)
                .ok_or_else(|| unavailable("a callable clause's saved facts"))?;
            for fact in facts {
                let fact = self.review_fact(fact, scope)?;
                rows.push(PackageReviewCallableContract {
                    kind,
                    result_case: result_case.clone(),
                    binding: clause.binding.as_ref().map(|name| name.as_str().to_owned()),
                    fact,
                });
            }
        }
        rows.sort();
        rows.dedup();
        Ok(rows)
    }
    /// effects.md, "Guarded crashes": each `crashes` clause names one cause,
    /// its route guards are alternatives, and an empty route list means `true`.
    /// The guards read the inputs as a `requires` does, so they are reviewed in
    /// the same positional scope. A `true` alternative covers the whole cause.
    pub(in crate::planning::package_review) fn signature_crash_routes<'clause>(
        &self,
        clauses: impl IntoIterator<
            Item = &'clause source_compiler::representations::source_state::signature::SignatureContract,
        >,
        scope: super::super::contracts::ContractScope<'_>,
    ) -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>> {
        use review_evidence::record::PackageReviewContractFact;
        use source_compiler::representations::source_state::signature::SignatureContractKind;
        let mut routes: Vec<PackagePolicyCrashRoute> = Vec::new();
        for clause in clauses {
            let SignatureContractKind::Crashes { cause, .. } = clause.kind else {
                continue;
            };
            use source_compiler::representations::source_state::signature::CrashCause;
            let cause = match cause {
                CrashCause::Trap => PackageReviewCrashCause::Trap,
                CrashCause::Abort => PackageReviewCrashCause::Abort,
            };
            let facts = self
                .typed()
                .proof_facts
                .span(clause.facts)
                .ok_or_else(|| unavailable("a crash clause's saved guards"))?;
            let mut guards = Vec::new();
            if facts.is_empty() {
                guards.push(PackagePolicyCrashGuard::Truth);
            }
            for fact in facts {
                match self.review_fact(fact, scope)? {
                    PackageReviewContractFact::Expression(guard) => {
                        guards.push(PackagePolicyCrashGuard::Expression(guard));
                    }
                    _ => return Err(unavailable("a crash guard that is not an expression")),
                }
            }
            match routes.iter_mut().find(|route| route.cause == cause) {
                Some(route) => route.alternative_guards.extend(guards),
                None => routes.push(PackagePolicyCrashRoute {
                    cause,
                    alternative_guards: guards,
                }),
            }
        }
        for route in &mut routes {
            if route
                .alternative_guards
                .contains(&PackagePolicyCrashGuard::Truth)
            {
                route.alternative_guards = vec![PackagePolicyCrashGuard::Truth];
            }
            route.alternative_guards.sort();
            route.alternative_guards.dedup();
        }
        routes.sort_by_key(|route| route.cause);
        Ok(routes)
    }
}

/// Join the portable identities in the accepted module to the exact source
/// declarations. Memberless service labels may appear in reach even though
/// there is no boundary method whose correspondence could name their owner.
pub(in crate::planning::package_review) fn reviewed_invocations(
    identities: &[ReviewedService],
    envelope: &terminal_psi::TerminalCallableEnvelope,
) -> Result<Vec<PackageReviewSynchronousInvocation>, Vec<Diagnostic>> {
    let mut invocations = envelope
        .invocations
        .iter()
        .map(|entry| entry.try_map_service(|service| reviewed_service(identities, *service)))
        .collect::<Result<Vec<_>, _>>()?;
    invocations.sort_unstable();
    Ok(invocations)
}

/// Exact service declarations named by the published contract or its checked body.
pub(in crate::planning::package_review) fn referenced_services(
    callable: &PackagePolicyCallable,
) -> impl Iterator<Item = &PackageReviewServiceIdentity> {
    let invocations = callable
        .declared_synchronous_invocations
        .iter()
        .flatten()
        .chain(&callable.realized_synchronous_invocations);
    let checked = &callable.checked_service_reach;
    callable
        .declared_service_reach
        .iter()
        .flatten()
        .chain(checked.realized().unwrap_or_default())
        .chain(checked.concrete().unwrap_or_default())
        .chain(invocations.filter_map(PackageReviewSynchronousInvocation::service))
}

fn instruction_services(
    original: &terminal_psi::UnoptimizedMachineBehavior,
) -> impl Iterator<Item = ServiceId> + '_ {
    original
        .operations
        .iter()
        .filter_map(|operation| match *operation {
            terminal_psi::UnoptimizedBehaviorOperation::InstructionService { service, .. } => {
                Some(service)
            }
            _ => None,
        })
}

/// Every instruction service must have checked body evidence in this review.
/// The original inventory retains effects even when optimization removed code.
fn validate_body_effect_inventory(
    module: &TerminalModule,
    retained: impl Fn(MachineId) -> bool,
) -> Result<(), Vec<Diagnostic>> {
    for body in &module.execution.unoptimized_behavior {
        if instruction_services(body).next().is_some() && !retained(body.machine) {
            return Err(unavailable("the accepted module's instruction authority"));
        }
    }
    for body in &module.machines {
        for operation in body.operations() {
            if let Some(terminal_psi::ExternalReach::InstructionService(Some(service))) =
                operation.kind.external_reach()
                && !(retained(body.id)
                    && module
                        .unoptimized_machine_behavior(body.id)
                        .is_some_and(|original| {
                            instruction_services(original).any(|named| named == service)
                        }))
            {
                return Err(unavailable(
                    "instruction authority without its original checked body",
                ));
            }
        }
    }
    Ok(())
}

pub(in crate::planning::package_review) fn body_effects(
    module: &TerminalModule,
    body: &terminal_psi::TerminalMachine,
    original: &terminal_psi::UnoptimizedMachineBehavior,
) -> Result<([Vec<ServiceId>; 2], [bool; 2]), Vec<Diagnostic>> {
    // Instructions reach their service and its parents without making a
    // synchronous entry. Keep the original checked effects through optimization.
    let mut instruction_reach: Vec<ServiceId> = Vec::new();
    let mut pending: Vec<_> = instruction_services(original).collect();
    while let Some(service) = pending.pop() {
        let Err(position) = lookup_sorted_tail_first(&instruction_reach, &service) else {
            continue;
        };
        let declaration = module
            .service(service)
            .ok_or_else(|| unavailable("an instruction's exact service declaration"))?;
        if position == instruction_reach.len() {
            instruction_reach.push(service);
        } else {
            instruction_reach.insert(position, service);
        }
        pending.extend_from_slice(&declaration.parents);
    }
    let calls_parameterized_helper = body
        .module_invocations()
        .map(|call| call.inputs.callee)
        .chain(body.call_formations.iter().filter_map(|f| f.tail_callee))
        .any(|callee| {
            module
                .execution
                .callables
                .machine_envelope(callee)
                .is_some_and(|envelope| {
                    envelope
                        .invocations
                        .iter()
                        .any(|entry| entry.parameter().is_some())
                })
        });
    if (body.callable_invocations().next().is_some() || calls_parameterized_helper)
        && let Some(envelope) = module.execution.callables.machine_envelope(body.id)
    {
        let mut reach = envelope.service_reach.clone();
        reach.extend(instruction_reach);
        let mut entries = envelope
            .invocations
            .iter()
            .filter_map(|invocation| invocation.service().copied())
            .collect::<Vec<_>>();
        if reach.len() > 1 {
            if !reach.is_sorted() {
                reach.sort_unstable();
            }
            reach.dedup();
        }
        if entries.len() > 1 {
            if !entries.is_sorted() {
                entries.sort_unstable();
            }
            entries.dedup();
        }
        return Ok(([reach, entries], [envelope.suspends, envelope.blocks]));
    }
    let mut rows = [instruction_reach, Vec::new()];
    let mut operational = [false; 2];
    for call in body.callable_invocations() {
        let envelope = &module
            .execution
            .callables
            .contract(call.inputs.contract)
            .ok_or_else(|| unavailable("the callable’s indirect call effects"))?
            .envelope;
        rows[0].extend_from_slice(&envelope.service_reach);
        for invocation in &envelope.invocations {
            if let Some(service) = invocation.service() {
                rows[1].push(*service);
            }
        }
        operational[0] |= envelope.suspends;
        operational[1] |= envelope.blocks;
    }
    let mut include = |callee, required| -> Result<(), Vec<Diagnostic>> {
        let ([reach, entries], [may_suspend, may_block]) = contribution(module, callee, required)?;
        rows[0].extend_from_slice(reach);
        rows[1].extend_from_slice(entries);
        operational[0] |= may_suspend;
        operational[1] |= may_block;
        Ok(())
    };
    for block in &body.blocks {
        for call in block
            .operations
            .iter()
            .filter_map(terminal_psi::Operation::declared_invocation)
        {
            include(call.callee, call.required_contract)?;
        }
        if let Some((_, call)) = block.terminator.declared_invocation() {
            include(call.callee, call.required_contract)?;
        }
    }
    // Edge cleanup calls and recursive frame reuse retain their calls apart
    // from explicit invocation rows. Their public contributions still apply.
    for operation in &original.operations {
        if let terminal_psi::UnoptimizedBehaviorOperation::NominalCleanup { callee, .. } = operation
        {
            include((*callee).into(), None)?;
        }
    }
    for formation in &body.call_formations {
        if let Some(callee) = formation.tail_callee {
            include(callee.into(), None)?;
        }
    }
    for row in &mut rows {
        if row.len() > 1 {
            if !row.is_sorted() {
                row.sort_unstable();
            }
            row.dedup();
        }
    }
    Ok((rows, operational))
}

fn contribution(
    module: &TerminalModule,
    callee: TargetMachineCallable,
    required: Option<semantic_vocabulary::ContractId>,
) -> Result<([&[ServiceId]; 2], [bool; 2]), Vec<Diagnostic>> {
    match callee {
        TargetMachineCallable::Machine(machine) => {
            let header = module
                .invocation_machine_contract(machine, required)
                .ok_or_else(|| unavailable("a call's exact public contract"))?;
            Ok((
                [
                    &header.published_service_ceiling,
                    &header.published_synchronous_entries,
                ],
                [header.published_may_suspend, header.published_may_block],
            ))
        }
        TargetMachineCallable::Boundary(boundary) => {
            if required.is_some() {
                return Err(unavailable("a selected boundary call's public association"));
            }
            let header = module
                .boundary_machine(boundary)
                .ok_or_else(|| unavailable("a call's boundary contract"))?;
            let operational = match &header.declaration {
                Some(declaration) => [
                    declaration.source.published_may_suspend,
                    declaration.source.published_may_block,
                ],
                // A generated field accessor (`layout::read`, `write`,
                // `take`, `swap` on a placed view) has no source
                // declaration. It runs directly and neither suspends nor
                // blocks: the rule the accepted operational judgment
                // applies to the same call (`static_reach`).
                None if terminal_semantics::static_reach::is_generated_accessor_boundary(
                    module, boundary,
                ) =>
                {
                    [false, false]
                }
                None => return Err(unavailable("the checked boundary operational contract")),
            };
            // A boundary contributes its public rows, not its owning trait
            // name. This is the same rule as the accepted ceiling judgment.
            Ok((
                [
                    &header.published_service_ceiling,
                    &header.published_synchronous_entries,
                ],
                operational,
            ))
        }
    }
}

/// Write frames use module-local field numbers. Review retains the formal's
/// authored position and the exact type/field identities instead, so another
/// compilation's numbering cannot change which sibling storage may be written.
impl PolicySource<'_> {
    /// Mathematical bodies have no runtime effects. Preserve every authored
    /// contract and distinguish checked definitions and laws from assumptions.
    fn mathematical_callable(
        &self,
        inventory: &CallableInventory<'_>,
        original: symbols::SymbolHandle,
        identity: PackageReviewNominalIdentity,
        role: PackagePolicyCallableRole,
        supply: PackageReviewCallableSupply,
    ) -> Result<PackagePolicyCallable, Vec<Diagnostic>> {
        let checked = supply == PackageReviewCallableSupply::CheckedBody;
        let source = inventory.source;
        let declaration = source
            .machine(original)
            .ok_or_else(|| unavailable("the mathematical callable's approved source machine"))?;
        let state = source
            .machine_states(declaration)
            .first()
            .ok_or_else(|| unavailable("the mathematical callable's source entry signature"))?;
        let mut reach = source.authored_service_reach_rows_for(original);
        let declared_service_reach = match (reach.next(), reach.next()) {
            (Some(row), None) if row.targets.is_empty() && !row.installation_bound => {
                Some(Vec::new())
            }
            (None, None) if checked => None,
            _ => return Err(unavailable("a mathematical callable's service reach")),
        };
        let has_crash_route = source
            .machine_contracts(declaration)
            .iter()
            .chain(source.state_contracts(state))
            .any(|clause| {
                matches!(
                    clause.kind,
                    source_compiler::representations::source_state::signature::SignatureContractKind::Crashes { .. }
                )
            });
        if !declaration.invokes.is_empty()
            || !declaration.satisfies.is_empty()
            || !declaration.conformance_bounds.is_empty()
            || declaration.service_reach_is_installation_bound
            || declaration.suspends
            || declaration.blocks
            || !declaration.suspends_keyword_source_spans.is_empty()
            || !declaration.blocks_keyword_source_spans.is_empty()
            || has_crash_route
            || !declaration.lifetime_parameters.is_empty()
            || !source.machine_type_parameters(declaration).is_empty()
        {
            return Err(unavailable(
                "a mathematical callable whose header promises an effect or binder",
            ));
        }
        for reference in source
            .state_parameters(state)
            .iter()
            .map(|parameter| parameter.type_reference)
            .chain(state.return_type.is_valid().then_some(state.return_type))
        {
            self.require_type_dependencies(
                original,
                reference,
                PackageReviewSemanticDependencyExposure::PublicInterface,
            )?;
        }
        let (parameter_types, result, elided_lifetimes) = source
            .exact_machine_definition_types(declaration, inventory.exact_sources)
            .ok_or_else(|| {
                unavailable("the mathematical callable's complete declared signature")
            })?;
        let parameters = source
            .state_parameters(state)
            .iter()
            .zip(parameter_types)
            .map(|(parameter, canonical)| PackageReviewSignatureParameter {
                name: parameter.name.as_str().to_owned(),
                type_identity: PackageReviewTypeIdentity { canonical },
                is_const: parameter.is_const,
                is_mutable: parameter.is_mutable,
            })
            .collect();
        let contracts = self.callable_contracts(declaration, state)?;
        let terminates = PackagePolicyTermination::Terminates {
            premises: Vec::new(),
        };
        Ok(PackagePolicyCallable {
            target_context: PackagePolicyTargetContext::TargetIndependent,
            role,
            identity,
            supply,
            spelling: declaration.spelling,
            lifetime_parameter_count: elided_lifetimes,
            type_parameters: Vec::new(),
            conformance_bounds: Vec::new(),
            parameters,
            native_callback_parameters: Vec::new(),
            return_type: state
                .return_type
                .is_valid()
                .then_some(PackageReviewTypeIdentity { canonical: result }),
            conformances: Vec::new(),
            operator_realizations: Vec::new(),
            requirement_realizations: Vec::new(),
            contracts,
            declared_service_reach,
            service_reach_dependency: PackagePolicyServiceReachDependency {
                concrete: Vec::new(),
                parameters: Vec::new(),
                members: Vec::new(),
            },
            checked_service_reach: if checked {
                PackageReviewCheckedServiceReach::CheckedBody {
                    realized: Vec::new(),
                    concrete: Vec::new(),
                }
            } else {
                PackageReviewCheckedServiceReach::NoCheckedBody
            },
            unresolved_installation_reaches: Vec::new(),
            declared_synchronous_invocations: Some(Vec::new()),
            realized_synchronous_invocations: Vec::new(),
            capability_flows: Vec::new(),
            reachable_capability_flows: Vec::new(),
            checked_may_suspend: false,
            checked_may_block: false,
            declared_may_suspend: Some(false),
            declared_may_block: Some(false),
            declared_termination: Some(terminates.clone()),
            checked_termination: terminates,
            checked_crash: PackagePolicyCrash {
                interface: PackageReviewCrashInterface::PublishedCeiling,
                published: Vec::new(),
                structural_runtime_requirements: None,
                inferred: if checked {
                    PackagePolicyInferredCrash::Complete { causes: Vec::new() }
                } else {
                    PackagePolicyInferredCrash::Unknown
                },
            },
            mutation: PackagePolicyMutation {
                completeness: PackageReviewWriteFrameCompleteness::Complete,
                paths: Vec::new(),
            },
        })
    }
}

fn mutation(
    module: &TerminalModule,
    header: &MachineContract,
) -> Result<PackagePolicyMutation, Vec<Diagnostic>> {
    let Some(portable) = terminal_semantics::borrowed_storage::portable_write_frame(module, header)
        .map_err(unavailable)?
    else {
        return Ok(PackagePolicyMutation {
            completeness: PackageReviewWriteFrameCompleteness::Opaque,
            paths: Vec::new(),
        });
    };
    let mut paths = Vec::with_capacity(portable.len());
    for entry in portable {
        let mut path = String::new();
        match entry {
            terminal_psi::PortableWriteEntry::NativeAddress { authored_parameter } => {
                review_evidence::record::write_framed_identity(
                    &mut path,
                    "parameter",
                    [authored_parameter.to_string().as_str()],
                )
                .map_err(|_| unavailable("a write frame's parameter identity"))?;
                review_evidence::record::write_framed_identity(&mut path, "native-address", [])
                    .map_err(|_| unavailable("a native write frame's target identity"))?;
            }
            terminal_psi::PortableWriteEntry::Structural {
                authored_parameter,
                fields,
            } => {
                review_evidence::record::write_framed_identity(
                    &mut path,
                    "parameter",
                    [authored_parameter.to_string().as_str()],
                )
                .map_err(|_| unavailable("a write frame's parameter identity"))?;
                for (owner_identity, field_identity) in &fields {
                    review_evidence::record::write_framed_identity(
                        &mut path,
                        "field",
                        [owner_identity.as_str(), field_identity.as_str()],
                    )
                    .map_err(|_| unavailable("a write frame's field identity"))?;
                }
            }
        }
        paths.push(path);
    }
    paths.sort();
    paths.dedup();
    Ok(PackagePolicyMutation {
        completeness: PackageReviewWriteFrameCompleteness::Complete,
        paths,
    })
}

fn crashes(
    header: &MachineContract,
    source: impl FnOnce() -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>>,
) -> Result<PackagePolicyCrash, Vec<Diagnostic>> {
    let Some(declared) = &header.declared_crash_routes else {
        let mut causes: Vec<_> = header
            .crash_routes
            .iter()
            .map(|route| reviewed_crash_cause(route.cause))
            .collect();
        causes.sort();
        causes.dedup();
        return Ok(PackagePolicyCrash {
            interface: PackageReviewCrashInterface::InternalInferred,
            published: Vec::new(),
            structural_runtime_requirements: None,
            inferred: PackagePolicyInferredCrash::Complete { causes },
        });
    };
    Ok(PackagePolicyCrash {
        interface: PackageReviewCrashInterface::PublishedCeiling,
        published: published_source_crash_routes(declared, source)?,
        structural_runtime_requirements: None,
        inferred: PackagePolicyInferredCrash::Unknown,
    })
}

fn reviewed_crash_cause(cause: semantic_vocabulary::CrashCause) -> PackageReviewCrashCause {
    match cause {
        semantic_vocabulary::CrashCause::Trap => PackageReviewCrashCause::Trap,
        semantic_vocabulary::CrashCause::Abort => PackageReviewCrashCause::Abort,
    }
}

pub(in crate::planning::package_review) fn published_crash_routes(
    declared: &[terminal_psi::CrashRouteBucket],
) -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>> {
    let mut published = Vec::new();
    for route in declared {
        if route.alternatives.as_slice() != [CrashRouteGuard::Truth] {
            return Err(unavailable(
                "the callable's conditional exported crash guards",
            ));
        }
        published.push(PackagePolicyCrashRoute {
            cause: reviewed_crash_cause(route.cause),
            alternative_guards: vec![PackagePolicyCrashGuard::Truth],
        });
    }
    published.sort_by_key(|route| route.cause);
    Ok(published)
}

/// A guarded route is reviewed from its source clause, which states the guard
/// over the callable's parameter positions. The checked buckets still decide
/// which causes are guarded, so the two readings must agree on both.
pub(in crate::planning::package_review) fn published_source_crash_routes(
    checked: &[terminal_psi::CrashRouteBucket],
    source: impl FnOnce() -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>>,
) -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>> {
    if checked
        .iter()
        .all(|route| route.alternatives.as_slice() == [CrashRouteGuard::Truth])
    {
        return published_crash_routes(checked);
    }
    let reviewed = source()?;
    let mut causes: Vec<_> = checked
        .iter()
        .map(|route| {
            (
                reviewed_crash_cause(route.cause),
                route.alternatives.contains(&CrashRouteGuard::Truth),
            )
        })
        .collect();
    causes.sort();
    causes.dedup();
    if !causes.iter().copied().eq(reviewed.iter().map(|route| {
        (
            route.cause,
            route.alternative_guards == [PackagePolicyCrashGuard::Truth],
        )
    })) {
        return Err(unavailable(
            "the callable's exported crash guards matching its checked routes",
        ));
    }
    Ok(reviewed)
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

fn contains_sorted<T: Ord>(slice: &[T], target: &T) -> bool {
    let Some(first) = slice.first() else {
        return false;
    };
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return false;
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => true,
        std::cmp::Ordering::Less => false,
        std::cmp::Ordering::Greater => {
            last_index > 1 && slice[1..last_index].binary_search(target).is_ok()
        }
    }
}

fn lookup_sorted_tail_first<T: Ord>(slice: &[T], target: &T) -> Result<usize, usize> {
    let Some(last) = slice.last() else {
        return Err(0);
    };
    let last_index = slice.len() - 1;
    match last.cmp(target) {
        std::cmp::Ordering::Less => return Err(slice.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match slice[0].cmp(target) {
        std::cmp::Ordering::Greater => Err(0),
        std::cmp::Ordering::Equal => Ok(0),
        std::cmp::Ordering::Less => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search(target) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
mod exposure_tests {
    #[test]
    fn exported_boundary_supply_exposes_its_contract_without_publishing_its_name() {
        use source_compiler::representations::{
            declaration_selection::AuthoredDeclarationSelectionExposure as Exposure,
            source_state::machine::Machine,
        };
        let mut machine = Machine {
            is_public: false,
            interface_exposure: Exposure::PublicInterface,
            supply_mode: source_declarations::MachineSupplyMode::Boundary,
            ..Default::default()
        };
        assert!(super::exposes_machine_interface(&machine));
        machine.interface_exposure = Exposure::PrivateImplementation;
        assert!(!super::exposes_machine_interface(&machine));
    }
}
