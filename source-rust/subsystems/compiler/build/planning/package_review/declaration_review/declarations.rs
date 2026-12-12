//! Reads declaration facts for review from the source the package judgment
//! accepted. It infers no behavior from syntax: callable behavior is read
//! separately from the retained module, and an unhandled declaration form makes
//! the review incomplete instead of vanishing from its inventory.

use super::super::contracts::ContractScope;
use super::super::input::PolicySource;
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackagePolicyDataShape, PackageReviewConstMeaning, PackageReviewDataField,
    PackageReviewDataKind, PackageReviewDataMember, PackageReviewDataProperties,
    PackageReviewNominalIdentity, PackageReviewSemanticDependencyExposure,
    PackageReviewTypeIdentity,
};
use semantic_vocabulary::PackageKeyIdentity;
use source_compiler::representations::source_state::TypedTrees;
use source_compiler::representations::source_state::data::{DataField, DataMember};
use source_compiler::representations::source_state::types::TypeReferenceHandle;
use symbols::SymbolHandle;

pub(in crate::planning::package_review) fn unavailable(
    what: impl std::fmt::Display,
) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(format!(
            "package review cannot retain {what} from the accepted declaration"
        ))
        .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
    ]
}

/// Both accepted source owners prepare their exact toolchain roster once.
/// Nominal projection keeps that owner with the declaration; a later source
/// context may not substitute its source numbers or diagnostic spelling.
pub(in crate::planning::package_review) fn nominal_identity(
    typed: &TypedTrees,
    toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    symbol: SymbolHandle,
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    compiler::reviewed_nominal_identity(typed, symbol, |file| {
        let position = lookup_sorted_toolchain_source(toolchain_sources, file.source_id.0)
            .ok_or_else(|| "toolchain declaration without its exact source".to_string())?;
        Ok(toolchain_sources[position].1)
    })
}

impl<'a> PolicySource<'a> {
    pub(in crate::planning::package_review) fn owns(
        &self,
        symbol: SymbolHandle,
        package: PackageKeyIdentity,
    ) -> Result<bool, Vec<Diagnostic>> {
        self.owns_in_scope(symbol, package, source_provenance::DependencyScope::Product)
    }

    pub(in crate::planning::package_review) fn owns_in_scope(
        &self,
        symbol: SymbolHandle,
        package: PackageKeyIdentity,
        scope: source_provenance::DependencyScope,
    ) -> Result<bool, Vec<Diagnostic>> {
        source_compiler::representations::source_state::source_subjects::contains(
            self.typed(),
            symbol,
            &[Some(package)],
            scope,
        )
        .map_err(unavailable)
    }

    pub(in crate::planning::package_review) fn nominal(
        &self,
        symbol: SymbolHandle,
    ) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
        nominal_identity(
            self.typed(),
            self.sources().exact_toolchain_sources(),
            symbol,
        )
    }

    pub(in crate::planning::package_review) fn type_identity(
        &self,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
    ) -> Result<PackageReviewTypeIdentity, Vec<Diagnostic>> {
        if !reference.is_valid() {
            return Err(unavailable("an absent declared type"));
        }
        self.require_type_dependencies(
            owner,
            reference,
            PackageReviewSemanticDependencyExposure::PublicInterface,
        )?;
        self.exact_signature_type_identity(reference)
    }

    pub(in crate::planning::package_review) fn type_identity_for_private_contract(
        &self,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
    ) -> Result<PackageReviewTypeIdentity, Vec<Diagnostic>> {
        self.require_type_dependencies(
            owner,
            reference,
            PackageReviewSemanticDependencyExposure::PrivateImplementation,
        )?;
        self.exact_signature_type_identity(reference)
    }

    fn exact_signature_type_identity(
        &self,
        reference: TypeReferenceHandle,
    ) -> Result<PackageReviewTypeIdentity, Vec<Diagnostic>> {
        let canonical = self
            .typed()
            .exact_owner_type_identity(
                source_compiler::representations::source_state::type_identity::ExactOwnerTypeIdentityRequest {
                    type_reference: reference,
                    lifetime_scope: None,
                    binders: &[],
                    substitutions: &[],
                    exact_toolchain_sources: self.sources().exact_toolchain_sources(),
                },
            )
            .and_then(|identity| self.typed().type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| unavailable("a type without a package-qualified identity"))?;
        Ok(PackageReviewTypeIdentity { canonical })
    }

    fn contract_declaration(&self, owner: SymbolHandle) -> SymbolHandle {
        let source = self.typed();
        let template = source
            .closed_requirement_application(owner)
            .map_or(owner, |application| application.template);
        source
            .trait_machine_signature(template)
            .map_or(template, |(service, _)| service.symbol)
    }

    fn exposes_contract(&self, declaration: SymbolHandle) -> Result<bool, Vec<Diagnostic>> {
        use source_compiler::representations::source_state::visibility::declaration_visibility;
        let source = self.typed();
        if let Some(machine) = source.machine_by_symbol(declaration) {
            return Ok(super::super::callables::exposes_machine_interface(machine));
        }
        declaration_visibility(source, declaration)
            .map(|visibility| visibility.is_public())
            .ok_or_else(|| unavailable("the visibility of a reviewed contract's declaration"))
    }

    pub(in crate::planning::package_review) fn require_type_dependencies(
        &self,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
        exposure: PackageReviewSemanticDependencyExposure,
    ) -> Result<(), Vec<Diagnostic>> {
        use source_compiler::representations::source_state::references::collect_type_symbol_dependencies;
        self.require_declaration_dependencies(
            owner,
            || collect_type_symbol_dependencies(self.typed(), reference),
            exposure,
        )
    }

    pub(super) fn require_declaration_dependencies<I: IntoIterator<Item = SymbolHandle>>(
        &self,
        owner: SymbolHandle,
        dependencies: impl FnOnce() -> I,
        exposure: PackageReviewSemanticDependencyExposure,
    ) -> Result<(), Vec<Diagnostic>> {
        use source_compiler::representations::source_state::visibility::declaration_visibility;
        let package = self
            .sources()
            .package_identity()
            .ok_or_else(|| unavailable("a type outside the reviewed package subject"))?;
        let source = self.typed();
        let declaration = self.contract_declaration(owner);
        // A supplier schema establishes the meaning of a grant. Only an
        // owned declaration contributes a dependency use to this package.
        let product_declaration = self.owns(declaration, package)?;
        if !product_declaration
            && !self.owns_in_scope(
                declaration,
                package,
                source_provenance::DependencyScope::Build,
            )?
        {
            return Ok(());
        }
        let exposure = if exposure == PackageReviewSemanticDependencyExposure::PublicInterface
            && !self.exposes_contract(declaration)?
        {
            PackageReviewSemanticDependencyExposure::PrivateImplementation
        } else {
            exposure
        };
        let symbols = &source.symbols;
        for symbol in dependencies() {
            if !symbols.symbols().nodes().is_valid(symbol) {
                return Err(unavailable("a stale declaration in a public type"));
            }
            // The signature walk retains value binders used by callback
            // predicates alongside the declarations referenced by their types.
            if matches!(
                symbols.get(symbol).kind,
                symbols::SymbolKind::BuiltinType
                    | symbols::SymbolKind::Parameter
                    | symbols::SymbolKind::TypeParameter
                    | symbols::SymbolKind::ConformanceParameter
            ) || symbols.fixed_core_declaration_for_symbol(symbol).is_some()
            {
                continue;
            }
            let dependency_owner = symbols.symbol_package_identity(symbol);
            if dependency_owner.is_some()
                && exposure == PackageReviewSemanticDependencyExposure::PublicInterface
                && !declaration_visibility(source, symbol)
                    .is_some_and(|declaration| declaration.is_public())
            {
                return Err(unavailable(format!(
                    "non-public declaration `{}` in the public type of `{}`",
                    symbols.display_path(symbol, "::"),
                    symbols.display_path(owner, "::"),
                )));
            }
            let dependency = self.nominal(symbol)?;
            if dependency_owner.is_some_and(|owner| owner != package) {
                // The carried-type evidence is keyed to a Product handoff.
                // A Build occurrence of the same package is a different supplier.
                if !product_declaration
                    || !symbols.symbol_is_in_dependency_scope(
                        symbol,
                        source_provenance::DependencyScope::Product,
                    )
                {
                    return Err(unavailable("the checked Build supplier of a carried type"));
                }
                self.carried_types.retain(dependency, exposure)?;
            }
        }
        Ok(())
    }

    pub(in crate::planning::package_review) fn contract_domain(
        &self,
        owner: SymbolHandle,
        symbol: SymbolHandle,
    ) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
        let domain = self
            .typed()
            .domain_definition(symbol)
            .ok_or_else(|| unavailable("a contract domain without its declaration"))?;
        let identity = self.nominal(symbol)?;
        if !domain.is_public {
            let declaration = self.contract_declaration(owner);
            let declaring = self.nominal(declaration)?;
            if declaring.owner != identity.owner || self.exposes_contract(declaration)? {
                return Err(unavailable(format!(
                    "private domain `{}` in the contract of `{}`",
                    domain.name.as_str(),
                    declaring.path
                )));
            }
        }
        self.require_declaration_dependencies(
            owner,
            || [symbol],
            PackageReviewSemanticDependencyExposure::PublicInterface,
        )?;
        Ok(identity)
    }

    fn field(
        &self,
        field: &DataField,
        owner: SymbolHandle,
    ) -> Result<PackageReviewDataField, Vec<Diagnostic>> {
        Ok(PackageReviewDataField {
            identity: field.identity,
            name: field.name.as_str().to_owned(),
            relevance: field.relevance,
            type_identity: self.declared_type(owner, field.type_reference)?,
        })
    }

    pub(in crate::planning::package_review) fn public_mathematical_definitions(
        &self,
        package: PackageKeyIdentity,
    ) -> Result<Vec<review_evidence::record::PackagePolicyMathematicalDefinition>, Vec<Diagnostic>>
    {
        use source_compiler::representations::source_state::mathematical::{
            MathematicalBody, MathematicalType,
        };
        let typed = self.typed();
        let mut definitions = Vec::new();
        for definition in typed
            .mathematical_definitions()
            .iter()
            .filter(|row| row.is_public && row.application.is_none())
        {
            if !self.owns(definition.symbol, package)? {
                continue;
            }
            let MathematicalBody::Definition(body) = definition.body else {
                return Err(unavailable(
                    "a public mathematical declaration without a transparent expression body",
                ));
            };
            if !definition.binders.is_empty() {
                return Err(unavailable(
                    "a public mathematical definition with static binders",
                ));
            }
            let ordinary = |handle| {
                if typed.mathematical_types.is_valid(handle)
                    && let MathematicalType::Ordinary(reference) = typed.mathematical_type(handle)
                {
                    return Ok(*reference);
                }
                Err(unavailable(
                    "a mathematical declaration with a higher-order type",
                ))
            };
            let mut inputs = Vec::new();
            let mut parameter_types = Vec::new();
            let parameters = typed.mathematical_parameters(definition.parameters);
            if parameters.len() != definition.parameters.len() {
                return Err(unavailable(
                    "a mathematical declaration with stale parameters",
                ));
            }
            for parameter in parameters.iter() {
                if parameter.relevance != language_core::BindingRelevance::Relevant
                    || !typed.symbols.symbols().nodes().is_valid(parameter.symbol)
                    || typed.symbols.get(parameter.symbol).parent != definition.symbol
                    || inputs.iter().any(|(symbol, _)| *symbol == parameter.symbol)
                {
                    return Err(unavailable(
                        "a mathematical definition without distinct declaration-owned value parameters",
                    ));
                }
                let reference = ordinary(parameter.ty)?;
                parameter_types.push(self.type_identity(definition.symbol, reference)?);
                inputs.push((parameter.symbol, reference));
            }
            let scope = ContractScope {
                owner: definition.symbol,
                subject: None,
                statics: Default::default(),
                parameters: super::super::contracts::ContractParameters::Mathematical(&inputs),
                result: None,
            };
            definitions.push(
                review_evidence::record::PackagePolicyMathematicalDefinition {
                    identity: self.nominal(definition.symbol)?,
                    parameter_types,
                    result_type: self
                        .type_identity(definition.symbol, ordinary(definition.result)?)?,
                    body: self.scoped_expression(body, scope, 0)?,
                },
            );
        }
        if definitions.len() > 1
            && !definitions.is_sorted_by(|left, right| left.identity <= right.identity)
        {
            definitions.sort_by(|left, right| left.identity.cmp(&right.identity));
        }
        Ok(definitions)
    }

    pub(in crate::planning::package_review) fn public_type_aliases(
        &self,
        package: PackageKeyIdentity,
    ) -> Result<Vec<review_evidence::record::PackagePolicyTypeAlias>, Vec<Diagnostic>> {
        let mut aliases = Vec::new();
        for alias in self
            .typed()
            .type_aliases()
            .iter()
            .filter(|row| row.is_public)
        {
            if !self.owns(alias.symbol, package)?
                && !self.owns_in_scope(
                    alias.symbol,
                    package,
                    source_provenance::DependencyScope::Build,
                )?
            {
                continue;
            }
            aliases.push(review_evidence::record::PackagePolicyTypeAlias {
                identity: self.nominal(alias.symbol)?,
                lifetime_parameter_count: alias.lifetime_parameters.len(),
                type_parameters: self.type_parameters(alias.symbol)?,
                conformance_bounds: self.conformance_bounds(
                    alias.symbol,
                    &alias.lifetime_parameters,
                    &alias.conformance_bounds,
                )?,
                expansion: self.declared_type(alias.symbol, alias.expansion)?,
            });
        }
        if aliases.len() > 1 && !aliases.is_sorted_by(|left, right| left.identity <= right.identity)
        {
            aliases.sort_by(|left, right| left.identity.cmp(&right.identity));
        }
        Ok(aliases)
    }

    pub(in crate::planning::package_review) fn public_data(
        &self,
        package: PackageKeyIdentity,
    ) -> Result<Vec<PackagePolicyDataShape>, Vec<Diagnostic>> {
        let mut rows = Vec::new();
        for definition in self
            .typed()
            .data_definitions()
            .iter()
            .filter(|row| row.is_public)
        {
            if !self.owns(definition.symbol, package)? {
                continue;
            }
            // Lifetime binders are retained by this declaration's exact
            // owner and count; field type identities name the ordinals in
            // that scope.
            if !definition.conformance_bounds.is_empty() || definition.quotient.is_some() {
                return Err(unavailable(
                    "this data declaration's complete generic or quotient signature",
                ));
            }
            let mut members = Vec::new();
            for member in self.typed().data_members(definition) {
                members.push(match member {
                    DataMember::Field(field) => {
                        PackageReviewDataMember::Field(self.field(field, definition.symbol)?)
                    }
                    DataMember::Variant(variant) => {
                        let mut retired = variant.retired_payload_identities.clone();
                        if retired.len() > 1 && !retired.windows(2).all(|pair| pair[0] < pair[1]) {
                            if !retired.is_sorted() {
                                retired.sort_unstable();
                            }
                            retired.dedup();
                        }
                        PackageReviewDataMember::Variant {
                            identity: variant.identity,
                            name: variant.name.as_str().to_owned(),
                            payload: self
                                .typed()
                                .data_payload_fields(variant)
                                .iter()
                                .map(|field| self.field(field, definition.symbol))
                                .collect::<Result<_, _>>()?,
                            retired_payload_identities: retired,
                        }
                    }
                });
            }
            let mut retired_identities = definition.retired_identities.clone();
            if retired_identities.len() > 1
                && !retired_identities.windows(2).all(|pair| pair[0] < pair[1])
            {
                if !retired_identities.is_sorted() {
                    retired_identities.sort_unstable();
                }
                retired_identities.dedup();
            }
            let scope = ContractScope {
                owner: definition.symbol,
                subject: Some((
                    definition.predicate_subject_symbol,
                    definition.predicate_subject_type,
                )),
                statics: self.typed().data_type_parameters(definition),
                parameters: Default::default(),
                result: None,
            };
            let mut invariants = self
                .typed()
                .proof_facts
                .span(definition.requires_facts)
                .ok_or_else(|| unavailable("a data invariant fact span"))?
                .iter()
                .map(|fact| self.review_fact(fact, scope))
                .collect::<Result<Vec<_>, _>>()?;
            if invariants.len() > 1 && !invariants.windows(2).all(|pair| pair[0] < pair[1]) {
                if !invariants.is_sorted() {
                    invariants.sort();
                }
                invariants.dedup();
            }
            rows.push(PackagePolicyDataShape {
                identity: self.nominal(definition.symbol)?,
                kind: PackageReviewDataKind::Ordinary,
                cleanup: definition
                    .cleanup_selection
                    .map(|selection| {
                        let typed = self.typed();
                        let table = &typed.expression_table;
                        if !table.static_machine_application_is_valid(selection.application) {
                            return Err(unavailable("the selected data cleanup application"));
                        }
                        let app = table.static_machine_application(selection.application);
                        // The checked cleanup receives the whole value. Its
                        // lifetime application may be inferred from that value,
                        // or explicitly pass the data's lifetimes in declaration
                        // order. Both are represented by the cleanup declaration.
                        let bindings =
                            table.static_machine_application_lifetimes(selection.application);
                        let nominal_cleanup = typed
                            .machine_by_symbol(app.registration_operation)
                            .is_some_and(|machine| {
                                let ordered_lifetimes = bindings.len()
                                    == machine.lifetime_parameters.len()
                                    && bindings.len() == definition.lifetime_parameters.len()
                                    && bindings
                                        .iter()
                                        .zip(&machine.lifetime_parameters)
                                        .zip(&definition.lifetime_parameters)
                                        .all(|((binding, parameter), own)| {
                                            binding.parameter == *parameter
                                                && binding.argument == *own
                                        });
                                machine.type_parameters.is_empty()
                                    && machine.conformance_bounds.is_empty()
                                    && (bindings.is_empty() || ordered_lifetimes)
                            });
                        if app.lexical_owner != definition.symbol
                            || app.registration_operation != app.binding_declaration
                            || !app.arguments.is_empty()
                            || !nominal_cleanup
                            || !app.bindings.is_empty()
                            || !app.input_selections.is_empty()
                            || !app.selected_machine_arguments.is_empty()
                            || app.conformance_selection.is_some()
                        {
                            return Err(unavailable(
                                "a data cleanup with explicit application arguments",
                            ));
                        }
                        self.nominal(app.registration_operation)
                    })
                    .transpose()?,
                supply: definition.supply_mode,
                lifetime_parameter_count: definition.lifetime_parameters.len(),
                type_parameters: self.type_parameters(definition.symbol)?,
                properties: PackageReviewDataProperties {
                    multiplicity: definition.properties.multiplicity,
                },
                zero_gated: definition.zero_gated,
                invariants,
                retired_identities,
                members,
            });
        }
        if rows.len() > 1 && !rows.is_sorted_by(|left, right| left.identity <= right.identity) {
            rows.sort_by(|left, right| left.identity.cmp(&right.identity));
        }
        Ok(rows)
    }

    pub(in crate::planning::package_review) fn public_consts(
        &self,
        package: PackageKeyIdentity,
    ) -> Result<Vec<review_evidence::record::PackageReviewConstShape>, Vec<Diagnostic>> {
        use review_evidence::record::PackageReviewConstShape;
        let mut rows = Vec::new();
        for declaration in self
            .typed()
            .const_declarations()
            .iter()
            .filter(|row| row.is_public)
        {
            // A public Build-scope constant also belongs to this package's API.
            if self
                .typed()
                .symbols
                .symbol_package_identity(declaration.symbol)
                != Some(package)
            {
                continue;
            }
            rows.push(PackageReviewConstShape {
                identity: self.nominal(declaration.symbol)?,
                declared_type: self.type_identity(declaration.symbol, declaration.declared_type)?,
                meaning: self.const_meaning(declaration, 0)?,
            });
        }
        if rows.len() > 1 && !rows.is_sorted_by(|left, right| left.identity <= right.identity) {
            rows.sort_by(|left, right| left.identity.cmp(&right.identity));
        }
        Ok(rows)
    }

    pub(in crate::planning::package_review) fn const_meaning(
        &self,
        declaration: &source_compiler::representations::source_state::constant::ConstDeclaration,
        depth: usize,
    ) -> Result<PackageReviewConstMeaning, Vec<Diagnostic>> {
        Ok(if declaration.pending_target_observation {
            PackageReviewConstMeaning::TargetDependent(self.scoped_const_initializer(
                declaration.authored_initializer,
                ContractScope {
                    owner: declaration.symbol,
                    subject: None,
                    statics: Default::default(),
                    parameters: Default::default(),
                    result: None,
                },
                depth,
            )?)
        } else {
            let value = declaration
                .evaluated_value
                .as_ref()
                .ok_or_else(|| unavailable("a constant without an evaluated value"))?;
            PackageReviewConstMeaning::Evaluated(match value {
                numeric_literals::EvaluatedConstant::Encoded(value) => value.clone(),
                numeric_literals::EvaluatedConstant::UndeterminedNaN(format) => {
                    format!("semantic-nan:{}", format.name())
                }
            })
        })
    }
}

fn lookup_sorted_toolchain_source(
    toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    target: usize,
) -> Option<usize> {
    let first = toolchain_sources.first()?;
    match first.0.0.cmp(&target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = toolchain_sources.len() - 1;
    if last_index == 0 {
        return None;
    }
    match toolchain_sources[last_index].0.0.cmp(&target) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                toolchain_sources[1..last_index]
                    .binary_search_by_key(&target, |(source, _)| source.0)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}
