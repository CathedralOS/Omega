// Joins each published `TerminalModule` service ID to its receiver application and unique source-free declaration metadata.
use super::super::declarations::unavailable;
use diagnostics::Diagnostic;
use review_evidence::record::{PackageReviewServiceIdentity, PackageReviewTypeIdentity};
use semantic_vocabulary::ServiceId;
use std::sync::Arc;
use terminal_psi::TerminalModule;

#[derive(Clone)]
pub(in crate::planning::package_review) struct ReviewedService {
    pub id: ServiceId,
    pub identity: PackageReviewServiceIdentity,
}

/// Source-free boundary service declaration metadata used to join published
/// `TerminalModule` services without reading `TypedTrees`.
#[derive(Clone)]
pub struct ReviewedServiceDeclaration {
    pub exact_identity: Arc<str>, // Key matched against `ServiceSchema::declaration` text.
    pub nominal: review_evidence::record::PackageReviewNominalIdentity,
    pub is_applied: bool, // True when the service's receiver application must be recorded alongside `nominal`.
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
    let mut indexed: Vec<(&str, usize)> = declarations
        .iter()
        .enumerate()
        .map(|(index, declaration)| (declaration.exact_identity.as_ref(), index))
        .collect();
    if indexed.len() > 1 {
        indexed.sort_unstable_by(|left_entry, right_entry| left_entry.0.cmp(right_entry.0));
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
            // Defer rejecting duplicate declarations until an exported service actually
            // resolves to this surface, so unused duplicate schemas do not fail review.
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DeclarationLookup<T> {
    Missing,
    Unique(T),
    Duplicate,
}

/// Looks up `key` in a key-sorted slice using a single binary search plus an
/// O(1) adjacent uniqueness check.
fn lookup_declaration_by_key<T: Copy>(entries: &[(&str, T)], key: &str) -> DeclarationLookup<T> {
    let start = first_sorted_index_by(entries, |entry| entry.0 < key);
    let Some(&(found_key, value)) = entries.get(start) else {
        return DeclarationLookup::Missing;
    };
    if found_key != key {
        return DeclarationLookup::Missing;
    }
    if entries
        .get(start + 1)
        .is_some_and(|&(next_key, _)| next_key == key)
    {
        return DeclarationLookup::Duplicate;
    }
    DeclarationLookup::Unique(value)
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
fn unique_entry_by_key<T: Copy>(entries: &[(&str, T)], key: &str) -> Option<T> {
    match lookup_declaration_by_key(entries, key) {
        DeclarationLookup::Unique(value) => Some(value),
        DeclarationLookup::Missing | DeclarationLookup::Duplicate => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unique_entry_by_key_accepts_unique_and_rejects_missing_or_duplicate() {
        let entries = vec![
            ("alpha", 10u32),
            ("beta", 20u32),
            ("beta", 21u32),
            ("gamma", 30u32),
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
