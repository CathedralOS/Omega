//! Join each accepted service ID to its receiver application and checked source declaration.
#[cfg(feature = "legacy-typed-trees")]
use super::super::declarations::nominal_identity;
use super::super::declarations::unavailable;
#[cfg(feature = "legacy-typed-trees")]
use super::super::input::PolicySource;
use diagnostics::Diagnostic;
#[cfg(feature = "legacy-typed-trees")]
use review_evidence::record::PackageReviewSynchronousInvocation;
use review_evidence::record::{PackageReviewServiceIdentity, PackageReviewTypeIdentity};
use semantic_vocabulary::ServiceId;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::signature::StateSignature;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::trait_definition::AppliedTraitScope;
use terminal_psi::TerminalModule;

#[derive(Clone)]
#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
pub(in crate::planning::package_review) struct ReviewedService {
    pub id: ServiceId,
    pub owner: symbols::SymbolHandle,
    pub identity: PackageReviewServiceIdentity,
}

/// Source-free boundary service declaration metadata used to join published
/// `TerminalModule` services without reading `TypedTrees`.
#[derive(Clone)]
pub struct ReviewedServiceDeclaration {
    pub exact_identity: String,
    pub owner: symbols::SymbolHandle,
    pub nominal: review_evidence::record::PackageReviewNominalIdentity,
    pub is_applied: bool,
}

/// Join each published service in `module` to its exact source-free declaration
/// metadata without touching legacy `TypedTrees`.
pub(in crate::planning::package_review) fn identities_from_declarations(
    declarations: &[ReviewedServiceDeclaration],
    module: &TerminalModule,
) -> Result<Vec<ReviewedService>, Vec<Diagnostic>> {
    if module.interfaces.services.is_empty() {
        return Ok(Vec::new());
    }
    let mut indexed: Vec<(String, usize)> = declarations
        .iter()
        .enumerate()
        .map(|(index, declaration)| (declaration.exact_identity.clone(), index))
        .collect();
    if indexed.len() > 1 {
        indexed.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    }
    let mut surfaces = Vec::with_capacity(module.interfaces.service_schemas.len());
    for schema in &module.interfaces.service_schemas {
        let key = module
            .identities
            .text(schema.declaration)
            .ok_or_else(|| unavailable("the checked schema's physical declaration"))?;
        match lookup_declaration_by_key(&indexed, key) {
            DeclarationLookup::Missing => {}
            DeclarationLookup::Unique(owner_index) => {
                surfaces.push((schema.application, schema, Some(owner_index)))
            }
            DeclarationLookup::Duplicate => surfaces.push((schema.application, schema, None)),
        }
    }
    if surfaces.len() > 1 {
        surfaces.sort_unstable_by_key(|&(app, _, _)| app);
        if surfaces.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(unavailable(
                "one Product declaration per service application",
            ));
        }
    }
    module
        .interfaces
        .services
        .iter()
        .map(|service| {
            let (_, schema, owner_index) =
                lookup_sorted_by_key(&surfaces, &service.identity, |&(app, _, _)| app)
                    .map(|slot| surfaces[slot])
                    .map_err(|_| unavailable("the exported service's complete receiver schema"))?;
            let application = module
                .identities
                .text(service.identity)
                .ok_or_else(|| unavailable("a service's exported application"))?;
            if schema.surface.root_application_identity() != Some(application) {
                return Err(unavailable(
                    "the same receiver on the service and its checked schema",
                ));
            }
            let owner_index = owner_index.ok_or_else(|| {
                unavailable("a unique original declaration of the exported service")
            })?;
            let owner = &declarations[owner_index];
            Ok(ReviewedService {
                id: service.id,
                owner: owner.owner,
                identity: PackageReviewServiceIdentity {
                    declaration: owner.nominal.clone(),
                    application: owner.is_applied.then(|| PackageReviewTypeIdentity {
                        canonical: application.to_owned(),
                    }),
                },
            })
        })
        .collect()
}

/// Every published service carries its receiver application and the exact owning
/// declaration in the Terminal module. Join the latter to the checked source.
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) fn identities(
    source: &source_compiler::representations::source_state::TypedTrees,
    module: &TerminalModule,
    exact_sources: &[(source_text::SourceId, [u8; 32])],
    purpose: source_provenance::DependencyScope,
) -> Result<Vec<ReviewedService>, Vec<Diagnostic>> {
    use source_compiler::representations::source_state::service_declarations::exact_identity;
    if module.interfaces.services.is_empty() {
        return Ok(Vec::new());
    }
    let mut declarations: Vec<ReviewedServiceDeclaration> = Vec::new();
    for slot in source.traits().iter().filter(|slot| {
        slot.is_boundary
            && source
                .symbols
                .symbol_is_in_dependency_scope(slot.symbol, purpose)
    }) {
        if let Ok(id) = exact_identity(source, slot.symbol, exact_sources) {
            let nominal = nominal_identity(source, exact_sources, slot.symbol)?;
            declarations.push(ReviewedServiceDeclaration {
                exact_identity: id,
                owner: slot.symbol,
                nominal,
                is_applied: !slot.type_parameters.is_empty()
                    || !slot.lifetime_parameters.is_empty(),
            });
        }
    }
    identities_from_declarations(&declarations, module)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DeclarationLookup<T> {
    Missing,
    Unique(T),
    Duplicate,
}

/// Looks up `key` in a key-sorted slice using a single binary search plus an
/// O(1) adjacent uniqueness check.
fn lookup_declaration_by_key<T: Copy>(entries: &[(String, T)], key: &str) -> DeclarationLookup<T> {
    let start = first_sorted_index_by(entries, |entry| entry.0.as_str() < key);
    let Some((found_key, value)) = entries.get(start) else {
        return DeclarationLookup::Missing;
    };
    if found_key != key {
        return DeclarationLookup::Missing;
    }
    if entries
        .get(start + 1)
        .is_some_and(|(next_key, _)| next_key == key)
    {
        return DeclarationLookup::Duplicate;
    }
    DeclarationLookup::Unique(*value)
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

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match key(first).cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match key(&slice[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by_key(target, key) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
fn unique_entry_by_key<T: Copy>(entries: &[(String, T)], key: &str) -> Option<T> {
    match lookup_declaration_by_key(entries, key) {
        DeclarationLookup::Unique(value) => Some(value),
        DeclarationLookup::Missing | DeclarationLookup::Duplicate => None,
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) fn reviewed_services(
    identities: &[ReviewedService],
    row: &[ServiceId],
) -> Result<Vec<PackageReviewServiceIdentity>, Vec<Diagnostic>> {
    let mut projected = row
        .iter()
        .map(|service| reviewed_service(identities, *service))
        .collect::<Result<Vec<_>, _>>()?;
    if projected.len() > 1 {
        projected.sort();
        projected.dedup();
    }
    Ok(projected)
}

#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) fn reviewed_service(
    identities: &[ReviewedService],
    service: ServiceId,
) -> Result<PackageReviewServiceIdentity, Vec<Diagnostic>> {
    let index = lookup_sorted_by_key(identities, &service, |row| row.id)
        .map_err(|_| unavailable("a service without its original applied declaration"))?;
    Ok(identities[index].identity.clone())
}

#[cfg(feature = "legacy-typed-trees")]
impl<'a> PolicySource<'a> {
    pub(in crate::planning::package_review) fn signature_service_reach(
        &self,
        signature: &StateSignature,
        receiver: Option<&AppliedTraitScope<'a>>,
    ) -> Result<Vec<PackageReviewServiceIdentity>, Vec<Diagnostic>> {
        let source = self.typed();
        let mut reach = Vec::new();
        for &id in source
            .service_reach_rows
            .services(signature.service_reach_row)
        {
            let mut members = Vec::new();
            source
                .service_effect_scope(id, receiver)
                .map_err(unavailable)?
                .try_visit(source, &mut |scope| {
                    if scope.declaration.is_boundary {
                        members.push(scope.clone());
                    }
                    Ok(())
                })
                .map_err(unavailable)?;
            for member in members {
                reach.push(self.effect_identity(&member)?);
            }
        }
        if reach.len() > 1 {
            reach.sort_unstable();
            reach.dedup();
        }
        Ok(reach)
    }

    pub(in crate::planning::package_review) fn signature_invocations(
        &self,
        signature: &StateSignature,
        receiver: Option<&AppliedTraitScope<'a>>,
    ) -> Result<Vec<PackageReviewSynchronousInvocation>, Vec<Diagnostic>> {
        use source_compiler::representations::source_state::invocations::{self, InvocationTarget};
        let source = self.typed();
        let mut synchronous = invocations::declared_signature_invocations(source, signature)
            .map_err(unavailable)?
            .into_iter()
            .map(|target| match target {
                InvocationTarget::Parameter(position) => {
                    Ok(PackageReviewSynchronousInvocation::Parameter(position))
                }
                InvocationTarget::Service(service) => self
                    .unapplied_service(service)
                    .map(PackageReviewSynchronousInvocation::Service),
                InvocationTarget::AppliedService(id) => source
                    .service_effect_scope(id, receiver)
                    .map_err(unavailable)
                    .and_then(|scope| self.effect_identity(&scope))
                    .map(PackageReviewSynchronousInvocation::Service),
            })
            .collect::<Result<Vec<_>, _>>()?;
        if synchronous.len() > 1 {
            synchronous.sort_unstable();
            synchronous.dedup();
        }
        Ok(synchronous)
    }

    /// A bare service reference carries no authority over other applications.
    pub(in crate::planning::package_review) fn unapplied_service(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Result<PackageReviewServiceIdentity, Vec<Diagnostic>> {
        let slot = self
            .typed()
            .trait_definition_by_symbol(symbol)
            .filter(|slot| {
                slot.is_boundary
                    && slot.type_parameters.is_empty()
                    && slot.lifetime_parameters.is_empty()
            })
            .ok_or_else(|| {
                unavailable("a boundary service's required static and lifetime application")
            })?;
        Ok(self.nominal(slot.symbol)?.into())
    }
    pub(in crate::planning::package_review) fn reviewed_requirement_service(
        &self,
        service: &source_compiler::publication::RequirementService,
    ) -> Result<PackageReviewServiceIdentity, Vec<Diagnostic>> {
        Ok(PackageReviewServiceIdentity {
            declaration: self.nominal(service.declaration)?,
            application: service
                .application
                .as_ref()
                .map(|canonical| PackageReviewTypeIdentity {
                    canonical: canonical.clone(),
                }),
        })
    }
    pub(in crate::planning::package_review) fn effect_identity(
        &self,
        scope: &source_compiler::representations::source_state::trait_definition::AppliedTraitScope<
            '_,
        >,
    ) -> Result<PackageReviewServiceIdentity, Vec<Diagnostic>> {
        let declaration = self.nominal(scope.declaration.symbol)?;
        if scope.declaration.type_parameters.is_empty()
            && scope.declaration.lifetime_parameters.is_empty()
        {
            return Ok(declaration.into());
        }
        let canonical = scope
            .portable_application_identity(self.typed())
            .and_then(|identity| self.typed().type_identity_text(identity))
            .ok_or_else(|| unavailable("a service's normalized static and lifetime inputs"))?;
        Ok(PackageReviewServiceIdentity {
            declaration,
            application: Some(PackageReviewTypeIdentity { canonical }),
        })
    }
    pub(in crate::planning::package_review) fn schema_effect_scope(
        &self,
        symbol: symbols::SymbolHandle,
        schema: &build_providers::plans::ServiceSchema,
    ) -> Result<
        source_compiler::representations::source_state::trait_definition::AppliedTraitScope<'a>,
        Vec<Diagnostic>,
    > {
        #[cfg(feature = "legacy-typed-trees")]
        use source_compiler::representations::source_state::trait_definition::AppliedTraitScope;
        let source = self.typed();
        let declaration = source
            .trait_definition_by_symbol(symbol)
            .filter(|slot| slot.is_boundary)
            .ok_or_else(|| unavailable("the owned declaration of a selected service"))?;
        if declaration.type_parameters.is_empty() && declaration.lifetime_parameters.is_empty() {
            return Ok(AppliedTraitScope::abstract_scope(declaration));
        }
        let requested = schema
            .root_application_identity()
            .ok_or_else(|| unavailable("a selected service's complete receiver application"))?;
        for root in source.applied_trait_roots() {
            let mut selected = None;
            root.try_visit(source, &mut |scope| {
                if scope.declaration.symbol == symbol
                    && scope
                        .portable_application_identity(source)
                        .and_then(|id| source.type_identity_text(id))
                        .as_deref()
                        == Some(requested)
                {
                    selected = Some(scope.clone());
                }
                Ok(())
            })
            .map_err(unavailable)?;
            if let Some(scope) = selected {
                return Ok(scope);
            }
        }
        Err(unavailable(
            "the typed source of the selected service application",
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unique_entry_by_key_accepts_unique_and_rejects_missing_or_duplicate() {
        let entries = vec![
            ("alpha".to_owned(), 10u32),
            ("beta".to_owned(), 20u32),
            ("beta".to_owned(), 21u32),
            ("gamma".to_owned(), 30u32),
        ];
        assert_eq!(unique_entry_by_key(&entries, "alpha"), Some(10));
        assert_eq!(unique_entry_by_key(&entries, "gamma"), Some(30));
        assert_eq!(unique_entry_by_key(&entries, "beta"), None);
        assert_eq!(unique_entry_by_key(&entries, "delta"), None);
        assert_eq!(unique_entry_by_key(&entries, "aaa"), None);

        assert_eq!(
            lookup_declaration_by_key(&entries, "alpha"),
            DeclarationLookup::Unique(10)
        );
        assert_eq!(
            lookup_declaration_by_key(&entries, "beta"),
            DeclarationLookup::Duplicate
        );
        assert_eq!(
            lookup_declaration_by_key(&entries, "delta"),
            DeclarationLookup::Missing
        );
    }
}
