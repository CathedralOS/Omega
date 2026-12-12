//! Collect authored provider declarations and validate each method row against
//! its boundary requirement and checked implementation.

use super::crash_and_callables::crash_routes_within;
use super::projection::{PreparedProvider, PreparedRow};
use super::{AcceptedDeclarations, AuthoredProvider, ReviewedProviders, symbol_key};
use crate::planning::package_review::declarations::unavailable;
use crate::planning::package_review::input::PolicySource;
use crate::planning::package_review::provider_rows::ProviderChoice;
use diagnostics::Diagnostic;
use review_evidence::record::{PackageReviewNominalIdentity, PackageReviewNominalOwner};
use semantic_vocabulary::MachineId;
use source_compiler::compile_product::provider_declarations::ProviderSelectionSubject;
use symbols::SymbolHandle;
use target::TargetProfile;
use terminal_psi::BoundaryMachineDeclaration;

impl PolicySource<'_> {
    pub(super) fn authored_providers(
        &self,
        target: TargetProfile,
    ) -> Result<(Vec<AuthoredProvider>, Vec<SymbolHandle>), Vec<Diagnostic>> {
        let source = self.typed();
        let mut supplies = self
            .declarations
            .supplied_declarations(target.target_name())?;
        if supplies.len() > 1 {
            supplies.sort_unstable_by(|left, right| {
                (
                    symbol_key(left.slot),
                    symbol_key(left.provider),
                    left.slot_application.as_deref(),
                    left.provider_application.as_deref(),
                )
                    .cmp(&(
                        symbol_key(right.slot),
                        symbol_key(right.provider),
                        right.slot_application.as_deref(),
                        right.provider_application.as_deref(),
                    ))
            });
            supplies.dedup_by(|left, right| {
                symbol_key(left.slot) == symbol_key(right.slot)
                    && symbol_key(left.provider) == symbol_key(right.provider)
                    && left.slot_application == right.slot_application
                    && left.provider_application == right.provider_application
            });
        }
        let mut explicit = Vec::new();
        for selection in self
            .declarations
            .explicit_providers()
            .iter()
            .filter(|selection| {
                selection
                    .target
                    .is_none_or(|profile| profile.canonical_name() == target.target_name())
            })
        {
            let ProviderSelectionSubject::BoundaryTrait(subject) = &selection.subject else {
                return Err(unavailable("the complete Build provider selection"));
            };
            let provider = &selection.provider_type;
            for selected in [subject, provider] {
                if source.symbols.symbol_package_identity(selected.symbol) != selected.package
                    || source.symbols.display_path(selected.symbol, "::") != selected.canonical_path
                {
                    return Err(unavailable("the exact Build provider selection custody"));
                }
            }
            let subject_application = if subject.applied {
                Some(
                    subject
                        .application_identity
                        .as_deref()
                        .ok_or_else(|| unavailable("the Build-selected service application"))?,
                )
            } else {
                None
            };
            let provider_application = if provider.applied {
                Some(
                    provider
                        .application_identity
                        .as_deref()
                        .ok_or_else(|| unavailable("the Build-selected provider application"))?,
                )
            } else {
                None
            };
            if lookup_sorted_by(&supplies, |entry| {
                (
                    symbol_key(entry.slot),
                    symbol_key(entry.provider),
                    entry.slot_application.as_deref(),
                    entry.provider_application.as_deref(),
                )
                    .cmp(&(
                        symbol_key(subject.symbol),
                        symbol_key(provider.symbol),
                        subject_application,
                        provider_application,
                    ))
            })
            .is_err()
            {
                return Err(unavailable(
                    "the exact active Build provider declaration and supply",
                ));
            }
            explicit.push(subject.symbol);
        }
        let mut authored = Vec::new();
        for supply in supplies {
            // Skip non-boundary traits; only boundary schemas match provider plans.
            if source
                .trait_definition_by_symbol(supply.slot)
                .is_none_or(|d| !d.is_boundary)
            {
                continue;
            }
            let provider_identity = match &supply.provider_application {
                Some(identity) => identity.clone(),
                None => source
                    .normalized_hermetic_symbol_identity(supply.provider)
                    .map_err(unavailable)?,
            };
            authored.push(AuthoredProvider {
                subject: supply.slot,
                provider: supply.provider,
                subject_owner: source.symbols.symbol_package_identity(supply.slot),
                provider_owner: source.symbols.symbol_package_identity(supply.provider),
                subject_path: source.symbols.display_path(supply.slot, "::"),
                subject_application: supply.slot_application,
                provider_identity,
                provider_application: supply.provider_application,
                provider_application_handle: supply.provider_application_handle,
            });
        }
        if authored.len() > 1 {
            authored.sort_unstable_by(|left, right| left.key().cmp(&right.key()));
        }
        Ok((authored, explicit))
    }

    pub(super) fn prepare_provider(
        &self,
        declarations: &AcceptedDeclarations<'_>,
        plan: ProviderChoice,
        choice: &AuthoredProvider,
        review: &mut ReviewedProviders,
    ) -> Result<PreparedProvider, Vec<Diagnostic>> {
        let source = self.typed();
        if plan.rows.len() != plan.method_count {
            return Err(unavailable(
                "one complete checked installation for the selected provider",
            ));
        }
        let service = source
            .trait_definition_by_symbol(choice.subject)
            .filter(|service| service.is_boundary)
            .ok_or_else(|| unavailable("the selected provider's declared service"))?;
        let schema_declaration = self.nominal(service.symbol)?;
        let local_service = plan.package.is_some() && choice.subject_owner == plan.package;
        let owned = match (choice.subject_owner, &schema_declaration.owner) {
            (Some(package), PackageReviewNominalOwner::Package(owner)) if *owner == package => {
                self.owns(service.symbol, package)?
            }
            (None, PackageReviewNominalOwner::ToolchainSource(_)) => true,
            _ => false,
        };
        if plan
            .schema
            .declaration
            .receiver_applications
            .iter()
            .any(|receiver| !receiver.lifetime_argument_identities.is_empty())
        {
            return Err(unavailable(
                "the selected service's checked lifetime substitution",
            ));
        }
        let receiver = self.schema_effect_scope(choice.subject, &plan.schema)?;
        let receiver_identity = self.effect_identity(&receiver)?;
        let declaring_scopes = source_compiler::representations::source_state::service_declarations::projection::inherited_scopes(
            source, receiver,
        )
        .map_err(|diagnostic| vec![diagnostic])?;
        let mut signatures = Vec::new();
        for declaring in &declaring_scopes {
            for signature in source.trait_machine_signatures(declaring.declaration) {
                signatures.push((symbol_key(signature.symbol), declaring, signature, true));
            }
        }
        if signatures.len() > 1 {
            signatures.sort_unstable_by_key(|&(key, _, _, _)| key);
            if signatures.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(unavailable("the unique declared provider requirement"));
            }
        }
        let mut remaining_signatures = signatures.len();
        if receiver_identity
            .application
            .as_ref()
            .map(|term| term.canonical.as_str())
            != choice.subject_application.as_deref()
            || signatures.len() != plan.schema.declaration.methods.len()
            || plan.method_count == 0
            || plan.method_count > signatures.len()
            || !owned
            || (!local_service && !service.is_public)
        {
            return Err(unavailable(
                "the selected provider's complete service application and source custody",
            ));
        }
        let provider_type_declaration = self.nominal(choice.provider)?;
        let provider_owned = match (
            plan.package,
            choice.provider_owner,
            &provider_type_declaration.owner,
        ) {
            (Some(package), Some(owner), PackageReviewNominalOwner::Package(declared))
                if owner == package && *declared == package =>
            {
                self.owns(choice.provider, package)?
            }
            (None, None, PackageReviewNominalOwner::ToolchainSource(_)) => true,
            _ => false,
        };
        if !provider_owned {
            return Err(unavailable(
                "the selected provider's local source declaration",
            ));
        }
        let conformance = source
            .conformance_by_symbol(choice.provider)
            .ok_or_else(|| unavailable("the selected provider's conformance declaration"))?;
        let provider_needs_application =
            !conformance.type_parameters.is_empty() || !conformance.lifetime_parameters.is_empty();
        if choice.provider_application.is_some() != provider_needs_application
            || plan.provider_application != choice.provider_application
        {
            return Err(unavailable(
                "the selected provider's complete static application",
            ));
        }
        if let Some(handle) = choice.provider_application_handle {
            if !source.product_operand_applications.is_valid(handle) {
                return Err(unavailable(
                    "the selected provider's prepared static arguments",
                ));
            }
            let applied = source.product_operand_applications.get(handle);
            let arguments: &[_] = applied
                .implementation
                .as_ref()
                .map(|implementation| implementation.arguments.as_ref())
                .or_else(|| {
                    applied
                        .argument
                        .application
                        .as_deref()
                        .map(|application| application.arguments.as_ref())
                })
                .unwrap_or(&[]);
            for argument in arguments {
                if argument.type_reference.is_valid() {
                    self.require_type_dependencies(
                        choice.provider,
                        argument.type_reference,
                        review_evidence::record::PackageReviewSemanticDependencyExposure::PrivateImplementation,
                    )?;
                }
            }
        }
        let declaration_symbols = &declarations.accepted.closure().elaboration().boundaries;
        let provider_rows = &plan.rows;
        if provider_rows
            .windows(2)
            .any(|pair| pair[0].requirement == pair[1].requirement)
        {
            return Err(unavailable("one selected row for the exact service method"));
        }
        let module = declarations.accepted.module();
        let mut projected_methods = Vec::with_capacity(provider_rows.len());
        let mut rows = Vec::with_capacity(provider_rows.len());
        for method in &plan.schema.declaration.methods {
            let canonical = plan.schema.identity_text(method.requirement_identity);
            let index = match lookup_sorted_by(provider_rows, |row| {
                row.requirement.as_str().cmp(canonical)
            }) {
                Ok(index) => index,
                Err(_) => {
                    // Uncalled generic boundary methods have no monomorphized
                    // implementation in Terminal Psi and are omitted by
                    // `logical_providers`. Confirm the missing row is an unused
                    // generic template with no required instances or candidates.
                    if !canonical.contains("$T") {
                        return Err(unavailable("one selected row for the exact service method"));
                    }
                    let omitted_idx = signatures
                        .iter()
                        .position(|&(_, declaring, signature, active)| {
                            if !active {
                                return false;
                            }
                            let owner = declaring.declaration;
                            source.trait_requirement_callable_identity_text(owner, signature)
                                == canonical
                                && source.trait_declaration_path(owner) == method.requirement_owner
                                && source.symbols.symbol_package_identity(owner.symbol)
                                    == method.requirement_owner_package_identity
                        })
                        .ok_or_else(|| unavailable("a single declared service requirement"))?;
                    signatures[omitted_idx].3 = false;
                    remaining_signatures -= 1;
                    let signature = signatures[omitted_idx].2;
                    let has_required_instance = module
                        .interfaces
                        .provider_instance_requirements
                        .iter()
                        .any(|obligations| {
                            obligations.package == method.requirement_owner_package_identity
                                && module.identities.text(obligations.template) == Some(canonical)
                                && !obligations.required_instances.is_empty()
                        });
                    let has_candidate = module.interfaces.provider_candidates.iter().any(|row| {
                        module.identities.text(row.source_requirement_identity) == Some(canonical)
                            && module.identities.text(row.provider_identity)
                                == Some(choice.provider_identity.as_str())
                    });
                    if !may_omit_unreached_generic_method(
                        canonical,
                        !source.state_signature_type_parameters(signature).is_empty(),
                        has_required_instance,
                        has_candidate,
                    ) {
                        return Err(unavailable("one selected row for the exact service method"));
                    }
                    continue;
                }
            };
            let selected = &provider_rows[index];
            let mut selected_method = None;
            let mut retired: Option<(SymbolHandle, usize)> = None;
            for &(boundary_id, candidate) in &selected.candidates {
                let index =
                    lookup_sorted_by_key(&declarations.boundaries, &boundary_id, |boundary| {
                        boundary.id
                    })
                    .map_err(|_| unavailable("the accepted service requirement contract"))?;
                let boundary = declarations.boundaries[index];
                let service_id = boundary
                    .owning_service
                    .ok_or_else(|| unavailable("the accepted requirement's service"))?;
                let original = declaration_symbols
                    .get(boundary.id)
                    .ok_or_else(|| unavailable("the accepted requirement's source declaration"))?;
                let application = source.closed_requirement_application(*original);
                let template = application.map_or(*original, |closed| closed.template);
                let sig_idx = match retired {
                    Some((known, known_idx)) if known == template => known_idx,
                    Some(_) => {
                        return Err(unavailable("a single declared service requirement"));
                    }
                    None => {
                        lookup_sorted_by_key(&signatures, &symbol_key(template), |&(k, _, _, _)| k)
                            .ok()
                            .filter(|&slot| signatures[slot].3)
                            .ok_or_else(|| unavailable("a single declared service requirement"))?
                    }
                };
                let (declaring, signature) = (signatures[sig_idx].1, signatures[sig_idx].2);
                retired = Some((template, sig_idx));
                let owner = declaring.declaration;
                let expected_service = if owner.is_boundary {
                    self.effect_identity(declaring)?
                } else {
                    receiver_identity.clone()
                };
                if source.trait_requirement_callable_identity_text(owner, signature) != canonical
                    || source.trait_declaration_path(owner) != method.requirement_owner
                    || source.symbols.symbol_package_identity(owner.symbol)
                        != method.requirement_owner_package_identity
                    || declarations.service(service_id)?.identity != expected_service
                {
                    return Err(unavailable(
                        "the selected method's exact declaring receiver",
                    ));
                }
                let checked_signature = if let Some(closed) = application {
                    let local_parameters = source.state_signature_type_parameters(signature);
                    let retained_local_arguments = all_local_arguments_retained(
                        closed.local_arguments.len(),
                        local_parameters.iter(),
                    );
                    if closed.declaring_trait != owner.symbol
                        || !source
                            .requirement_application_matches_contract_scope(*original, declaring)
                        || (!closed.local_arguments.is_empty() && !retained_local_arguments)
                    {
                        return Err(unavailable("the selected provider's exact applied method"));
                    }
                    // When multiple instantiations share a plan row, record the
                    // generic method's declared signature instead of one instance.
                    if selected.candidates.len() > 1
                        && !closed.local_arguments.is_empty()
                        && declaring.keeps_declared_signatures(source)
                    {
                        signature
                    } else {
                        closed.signature
                    }
                } else if declaring.keeps_declared_signatures(source) {
                    signature
                } else {
                    return Err(unavailable(
                        "the selected provider's applied requirement signature",
                    ));
                };
                let requirement = self.nominal(signature.symbol)?;
                let row = self.prepare_row(
                    declarations,
                    canonical,
                    signature.service_reach_is_installation_bound,
                    candidate,
                    boundary,
                    requirement.clone(),
                )?;
                let (projected, _) = self.checked_method(
                    checked_signature,
                    boundary,
                    method,
                    &plan.schema,
                    requirement,
                    self.nominal(owner.symbol)?,
                    Some(&expected_service),
                    declarations,
                    selected.candidates.len() > 1
                        && application.is_some_and(|closed| !closed.local_arguments.is_empty()),
                )?;
                // Multiple generic instantiations map to one schema method;
                // ensure they match and record the row once.
                match &selected_method {
                    None => selected_method = Some((projected, row)),
                    Some((first, first_row)) if *first == projected && *first_row == row => {}
                    Some(_) => {
                        return Err(unavailable(
                            "one complete checked installation for the selected provider",
                        ));
                    }
                }
                review.boundaries.push(boundary.id);
                review.services.push(service_id);
                review.services.extend(&boundary.published_service_ceiling);
                review
                    .services
                    .extend(&boundary.published_synchronous_entries);
            }
            let (Some((projected, row)), Some((_, sig_idx))) = (selected_method, retired) else {
                return Err(unavailable(
                    "one complete checked installation for the selected provider",
                ));
            };
            if signatures[sig_idx].3 {
                signatures[sig_idx].3 = false;
                remaining_signatures -= 1;
            }
            projected_methods.push(projected);
            rows.push(row);
        }
        if remaining_signatures != 0 || projected_methods.len() != provider_rows.len() {
            return Err(unavailable("one selected row for the exact service method"));
        }
        Ok(PreparedProvider {
            schema: receiver_identity,
            provider: provider_type_declaration,
            provider_application: choice
                .provider_application
                .clone()
                .map(|canonical| review_evidence::record::PackageReviewTypeIdentity { canonical }),
            methods: projected_methods,
            rows,
        })
    }

    fn prepare_row(
        &self,
        declarations: &AcceptedDeclarations<'_>,
        canonical: &str,
        installation_bound: bool,
        candidate: MachineId,
        boundary: &BoundaryMachineDeclaration,
        requirement: PackageReviewNominalIdentity,
    ) -> Result<PreparedRow, Vec<Diagnostic>> {
        let index = lookup_sorted_by_key(&declarations.bodies, &candidate, |body| body.id)
            .map_err(|_| unavailable("the selected provider's checked body"))?;
        let body = declarations.bodies[index];
        let index = lookup_sorted_by_key(&declarations.behaviors, &candidate, |body| body.machine)
            .map_err(|_| {
                unavailable("the selected provider's original checked behavior inventory")
            })?;
        let ([reach, invocations], [may_suspend, may_block]) =
            crate::planning::package_review::callables::body_effects(
                declarations.accepted.module(),
                body,
                declarations.behaviors[index],
            )?;
        let mut realization = *declarations
            .accepted
            .closure()
            .elaboration()
            .machines
            .get(candidate)
            .ok_or_else(|| unavailable("the selected provider's original declaration"))?;
        let mut seen = Vec::new();
        while let Some(receipt) = self
            .typed()
            .machine_instantiation(realization)
            .map_err(|_| unavailable("the selected provider's declaration"))?
        {
            if seen.contains(&realization) {
                return Err(unavailable("a non-cyclic provider realization"));
            }
            seen.push(realization);
            realization = receipt.template();
        }
        // Allow the implementation to use any subset of the boundary's
        // declared service reach and synchronous-entry ceilings.
        let outside_reach = reach
            .iter()
            .chain(&body.contract.published_service_ceiling)
            .any(|service| !contains_sorted(&boundary.published_service_ceiling, service));
        let outside_invocations = invocations
            .iter()
            .chain(&body.contract.published_synchronous_entries)
            .any(|service| !contains_sorted(&boundary.published_synchronous_entries, service));
        let ceiling = &boundary
            .declaration
            .as_ref()
            .ok_or_else(|| unavailable("the selected provider's checked boundary declaration"))?
            .source;
        // An unconditional crash route covers any narrower body guard for that
        // cause; a guarded route covers only a matching predicate on the same params.
        if outside_reach
            || outside_invocations
            || ((may_suspend || body.contract.published_may_suspend)
                && !ceiling.published_may_suspend)
            || ((may_block || body.contract.published_may_block) && !ceiling.published_may_block)
            || !crash_routes_within(body, boundary)
        {
            return Err(unavailable(
                "provider effects within the selected requirement's checked limit",
            ));
        }
        Ok(PreparedRow {
            canonical: canonical.to_owned(),
            requirement,
            realization: self.nominal(realization)?,
            installation_bound,
            upper_bound: boundary.published_service_ceiling.clone(),
        })
    }
}

fn may_omit_unreached_generic_method(
    canonical: &str,
    has_type_parameters: bool,
    has_required_instance: bool,
    has_candidate: bool,
) -> bool {
    canonical.contains("$T") && has_type_parameters && !has_required_instance && !has_candidate
}

fn all_local_arguments_retained<'a>(
    local_argument_count: usize,
    mut local_parameters: impl ExactSizeIterator<
        Item = &'a source_compiler::representations::source_state::data::TypeParameter,
    >,
) -> bool {
    use source_compiler::representations::source_state::data::TypeParameterKind;
    local_argument_count == local_parameters.len()
        && local_parameters.all(|parameter| {
            matches!(
                parameter.kind,
                TypeParameterKind::Type
                    | TypeParameterKind::Const { .. }
                    | TypeParameterKind::Value { .. }
                    | TypeParameterKind::Machine { .. }
                    | TypeParameterKind::Implementation
            )
        })
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by(compare) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    lookup_sorted_by(slice, |entry| key(entry).cmp(target))
}

fn contains_sorted<T: Ord>(slice: &[T], target: &T) -> bool {
    lookup_sorted_by(slice, |entry| entry.cmp(target)).is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn omitted_provider_method_requires_unreached_generic_template_without_instances_or_candidates()
    {
        assert!(may_omit_unreached_generic_method(
            "system::ObjectiveC::send_byte_string<$T0>",
            true,
            false,
            false,
        ));
        assert!(!may_omit_unreached_generic_method(
            "system::ObjectiveC::send",
            false,
            false,
            false,
        ));
        assert!(!may_omit_unreached_generic_method(
            "system::ObjectiveC::send_byte_string<$T0>",
            false,
            false,
            false,
        ));
        assert!(!may_omit_unreached_generic_method(
            "system::ObjectiveC::send_byte_string<$T0>",
            true,
            true,
            false,
        ));
        assert!(!may_omit_unreached_generic_method(
            "system::ObjectiveC::send_byte_string<$T0>",
            true,
            false,
            true,
        ));
    }
}
