//! Reads declaration facts for review from the source the package judgment
//! accepted. It infers no behavior from syntax: callable behavior is read
//! separately from the retained module, and an unhandled declaration form makes
//! the review incomplete instead of vanishing from its inventory.

#[cfg(feature = "legacy-typed-trees")]
use super::super::contracts::ContractScope;
#[cfg(feature = "legacy-typed-trees")]
use super::super::input::PolicySource;
use diagnostics::Diagnostic;
use review_evidence::record::PackageReviewNominalIdentity;
#[cfg(feature = "legacy-typed-trees")]
use review_evidence::record::{
    PackagePolicyDataShape, PackageReviewConstMeaning, PackageReviewDataField,
    PackageReviewDataKind, PackageReviewDataMember, PackageReviewDataProperties,
    PackageReviewSemanticDependencyExposure, PackageReviewTypeIdentity,
};
use semantic_vocabulary::PackageKeyIdentity;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::TypedTrees;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::data::{DataField, DataMember};
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::types::TypeReferenceHandle;
#[cfg(feature = "legacy-typed-trees")]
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

/// Source-free package ownership predicate matching `source_subjects::contains`
/// for Product/Build review without touching `TypedTrees`.
#[allow(dead_code)]
pub(in crate::planning::package_review) fn owns_in_scope_from_file(
    file: &source_admission::SourceFile,
    source_is_selected: bool,
    package: PackageKeyIdentity,
    scope: source_provenance::DependencyScope,
) -> bool {
    source_is_selected
        && !file.origin.is_toolchain()
        && file.dependency_scope == scope
        && file.package_identity == Some(package)
}

/// Source-free nominal identity builder matching `compiler::reviewed_nominal_identity`
/// over `(SourceFile, declaration_path, toolchain_sources)` without `TypedTrees`.
#[allow(dead_code)]
pub(in crate::planning::package_review) fn nominal_identity_from_parts(
    file: &source_admission::SourceFile,
    declaration_path: &str,
    toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    use review_evidence::record::{
        PackageReviewNominalOwner, PackageReviewToolchainSourceIdentity,
    };

    if declaration_path.is_empty() {
        return Err(unavailable("a declaration without a stable path"));
    }
    let owner = if let Some(package) = file.package_identity {
        PackageReviewNominalOwner::Package(package)
    } else if file.origin.is_toolchain() {
        let position = lookup_sorted_toolchain_source(toolchain_sources, file.source_id.0)
            .ok_or_else(|| unavailable("a toolchain declaration without its exact source"))?;
        PackageReviewNominalOwner::ToolchainSource(PackageReviewToolchainSourceIdentity {
            digest: toolchain_sources[position].1,
        })
    } else {
        return Err(unavailable(
            "a declaration without package or toolchain custody",
        ));
    };
    Ok(PackageReviewNominalIdentity {
        owner,
        path: declaration_path.to_owned(),
    })
}

/// Both accepted source owners prepare their exact toolchain roster once.
/// Nominal projection keeps that owner with the declaration; a later source
/// context may not substitute its source numbers or diagnostic spelling.
#[cfg(feature = "legacy-typed-trees")]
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

/// Compare authored inputs only. No executable evidence crosses scopes.
#[cfg(feature = "legacy-typed-trees")]
pub(super) fn same_product_source(
    build: &source_admission::SourceFile,
    product: &source_admission::SourceFile,
) -> bool {
    use source_provenance::DependencyScope;
    build.dependency_scope == DependencyScope::Build
        && product.dependency_scope == DependencyScope::Product
        && build.package_identity.is_some()
        && build.package_identity == product.package_identity
        && build.path == product.path
        && build.package_root == product.package_root
        && build.origin == product.origin
        && build.resolution_stratum == product.resolution_stratum
        && build.source == product.source
}

/// The same source can be checked separately for Product and Build. Only
/// matching complete rows from distinct scopes represent one public contract.
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) fn merge_scopes<Row: Eq>(
    mut product: Vec<Row>,
    mut build: Vec<Row>,
    identity: impl Fn(&Row) -> &PackageReviewNominalIdentity,
) -> Result<Vec<Row>, Vec<Diagnostic>> {
    for rows in [&mut product, &mut build] {
        rows.sort_unstable_by(|left, right| identity(left).cmp(identity(right)));
        if rows
            .windows(2)
            .any(|pair| identity(&pair[0]) == identity(&pair[1]))
        {
            return Err(unavailable("repeated declarations in one checked scope"));
        }
    }
    let product_count = product.len();
    for row in build {
        match product[..product_count].binary_search_by(|other| identity(other).cmp(identity(&row)))
        {
            Ok(index) if product[index] != row => {
                return Err(unavailable(format!(
                    "different Build and Product contracts for `{}`",
                    identity(&row).path
                )));
            }
            Ok(_) => {}
            Err(_) => product.push(row),
        }
    }
    if product.len() != product_count {
        product.sort_unstable_by(|left, right| identity(left).cmp(identity(right)));
    }
    Ok(product)
}

#[cfg(feature = "legacy-typed-trees")]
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
        let mut product = Vec::new();
        let mut build = Vec::new();
        for definition in typed
            .mathematical_definitions()
            .iter()
            .filter(|row| row.is_public && row.application.is_none())
        {
            let rows = if self.owns(definition.symbol, package)? {
                &mut product
            } else if self.owns_in_scope(
                definition.symbol,
                package,
                source_provenance::DependencyScope::Build,
            )? {
                &mut build
            } else {
                continue;
            };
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
            rows.push(
                review_evidence::record::PackagePolicyMathematicalDefinition {
                    identity: self.nominal(definition.symbol)?,
                    parameter_types,
                    result_type: self
                        .type_identity(definition.symbol, ordinary(definition.result)?)?,
                    body: self.scoped_expression(body, scope, 0)?,
                },
            );
        }
        merge_scopes(product, build, |row| &row.identity)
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
        let mut product = Vec::new();
        let mut build = Vec::new();
        for definition in self
            .typed()
            .data_definitions()
            .iter()
            .filter(|row| row.is_public)
        {
            let rows = if self.owns(definition.symbol, package)? {
                &mut product
            } else if self.owns_in_scope(
                definition.symbol,
                package,
                source_provenance::DependencyScope::Build,
            )? {
                &mut build
            } else {
                continue;
            };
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
                cleanup: self
                    .typed()
                    .nominal_data_cleanup_operation(definition)
                    .map_err(unavailable)?
                    .map(|operation| self.nominal(operation))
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
        merge_scopes(product, build, |row| &row.identity)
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

#[cfg(test)]
mod tests {
    use super::*;
    use review_evidence::record::{
        PackagePolicyCallableRole, PackageReviewCallableSupply, PackageReviewNominalOwner,
        PackageReviewToolchainSourceIdentity,
    };
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use source_provenance::DependencyScope;
    use std::path::PathBuf;

    #[test]
    fn package_review_merges_only_equal_contracts_from_distinct_scopes() {
        let package = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let data = |path: &str| PackagePolicyDataShape {
            identity: PackageReviewNominalIdentity {
                owner: PackageReviewNominalOwner::Package(package),
                path: path.into(),
            },
            kind: PackageReviewDataKind::Ordinary,
            cleanup: None,
            supply: language_core::DataSupplyMode::CheckedShape,
            lifetime_parameter_count: 0,
            type_parameters: Vec::new(),
            properties: PackageReviewDataProperties {
                multiplicity: Default::default(),
            },
            zero_gated: false,
            invariants: Vec::new(),
            retired_identities: vec![3],
            members: Vec::new(),
        };
        let shared = data("shared.omg::Record");
        let build_only = data("build.omg::Input");
        let merge = |product, build| {
            merge_scopes(product, build, |row: &PackagePolicyDataShape| &row.identity)
        };
        assert_eq!(
            merge(
                vec![shared.clone()],
                vec![shared.clone(), build_only.clone()]
            )
            .unwrap(),
            [build_only, shared.clone()]
        );
        let mut changed = shared.clone();
        changed.retired_identities.clear();
        assert!(merge(vec![shared.clone()], vec![changed]).is_err());
        let repeated = vec![shared.clone(), shared];
        assert!(merge(repeated.clone(), Vec::new()).is_err());
        assert!(merge(Vec::new(), repeated).is_err());
    }

    fn file(
        path: &str,
        owner: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        scope: DependencyScope,
    ) -> source_admission::SourceFile {
        let mut sources = source_compiler::representations::source_inputs::SourceMap::default();
        sources
            .add_checked_instance(
                PathBuf::from(path),
                "machine m() {}".to_owned(),
                PathBuf::from("pkg"),
                owner,
                origin,
                SourceResolutionStratum::Base,
                scope,
            )
            .clone()
    }

    #[test]
    fn package_review_product_sibling_requires_the_exact_cross_scope_source() {
        let package = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let build = file(
            "pkg/helper.omg",
            Some(package),
            SourceOrigin::User,
            DependencyScope::Build,
        );
        let mut product = build.clone();
        assert!(!same_product_source(&build, &product));
        product.dependency_scope = DependencyScope::Product;
        assert!(same_product_source(&build, &product));
        let mut foreign = product.clone();
        foreign.package_identity = PackageKeyIdentity::from_digest([2; 32]);
        assert!(!same_product_source(&build, &foreign));
        product.source = "machine m() { refuse(); }".into();
        assert!(!same_product_source(&build, &product));
    }

    #[test]
    fn source_free_package_review_ownership_and_nominal_identities_enforce_custody() {
        let pkg = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let other = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let product_file = file(
            "pkg/main.omg",
            Some(pkg),
            SourceOrigin::User,
            DependencyScope::Product,
        );
        let build_file = file(
            "pkg/build.omg",
            Some(pkg),
            SourceOrigin::User,
            DependencyScope::Build,
        );
        let toolchain_file = file(
            "core/lib.omg",
            None,
            SourceOrigin::Toolchain,
            DependencyScope::Product,
        );
        let unowned_user = file(
            "pkg/anon.omg",
            None,
            SourceOrigin::User,
            DependencyScope::Product,
        );

        assert!(owns_in_scope_from_file(
            &product_file,
            true,
            pkg,
            DependencyScope::Product
        ));
        assert!(!owns_in_scope_from_file(
            &product_file,
            false,
            pkg,
            DependencyScope::Product
        ));
        assert!(!owns_in_scope_from_file(
            &product_file,
            true,
            other,
            DependencyScope::Product
        ));
        assert!(!owns_in_scope_from_file(
            &build_file,
            true,
            pkg,
            DependencyScope::Product
        ));
        assert!(!owns_in_scope_from_file(
            &toolchain_file,
            true,
            pkg,
            DependencyScope::Product
        ));

        let pkg_nominal = nominal_identity_from_parts(&product_file, "Foo::bar", &[]).unwrap();
        assert_eq!(pkg_nominal.owner, PackageReviewNominalOwner::Package(pkg));
        assert_eq!(pkg_nominal.path, "Foo::bar");

        let digest = [9u8; 32];
        let tc_nominal = nominal_identity_from_parts(
            &toolchain_file,
            "Core::Item",
            &[(toolchain_file.source_id, digest)],
        )
        .unwrap();
        assert_eq!(
            tc_nominal.owner,
            PackageReviewNominalOwner::ToolchainSource(PackageReviewToolchainSourceIdentity {
                digest
            })
        );

        // Missing toolchain digest, unowned user file, and empty path fail closed.
        assert!(nominal_identity_from_parts(&toolchain_file, "Core::Item", &[]).is_err());
        assert!(nominal_identity_from_parts(&unowned_user, "Anon", &[]).is_err());
        assert!(nominal_identity_from_parts(&product_file, "", &[]).is_err());

        // Source-free callable role classification.
        assert_eq!(
            super::super::callables::callable_role_from_supply(
                source_declarations::MachineSupplyMode::AdmissionClaim,
                true,
            )
            .unwrap(),
            (
                PackagePolicyCallableRole::Boundary,
                PackageReviewCallableSupply::AdmissionClaim,
            )
        );
        assert_eq!(
            super::super::callables::callable_role_from_supply(
                source_declarations::MachineSupplyMode::AdmissionClaim,
                false,
            )
            .unwrap(),
            (
                PackagePolicyCallableRole::PrivateAssumption,
                PackageReviewCallableSupply::AdmissionClaim,
            )
        );
    }
}
