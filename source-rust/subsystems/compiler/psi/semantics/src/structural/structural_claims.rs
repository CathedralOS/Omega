use semantic_vocabulary::{ScalarType, StructuralTypeId};
use terminal_psi::{
    StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralResultClaimBinding, StructuralTypeDeclaration,
};

#[derive(Clone, Copy)]
struct SortedUniqueDeclarations<'a>(&'a [&'a StructuralTypeDeclaration]);

impl<'a> crate::StructuralDeclarations<'a> for SortedUniqueDeclarations<'a> {
    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.0
            .binary_search_by_key(&id, |row| row.id)
            .ok()
            .map(|index| self.0[index])
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration> {
        let declaration = self.unique(view)?;
        terminal_psi::types::representation_views::declaration(
            std::iter::once(declaration),
            view,
            stored,
        )
    }

    fn inline_carrier(
        &self,
        field: &StructuralFieldDeclaration,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if field.relevance.is_erased() {
            return None;
        }
        let carrier = self.unique(field.inline_carrier?)?;
        crate::inline_carrier_declaration(std::iter::once(carrier), field)
    }

    fn leaf_declaration(
        &self,
        field_type: &StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if let StructuralFieldType::Structural(id) = field_type {
            return self.unique(*id);
        }
        field_type.leaf_declaration(self.0.iter().copied())
    }
}

pub fn structural_claim_paths_may_overlap<'types>(
    declarations: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    left: &[StructuralPathSegment],
    right: &[StructuralPathSegment],
) -> Option<bool> {
    crate::canonical_static_projection(declarations.clone(), root, left)?;
    crate::canonical_static_projection(declarations, root, right)?;
    Some(left.starts_with(right) || right.starts_with(left))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResultClaimCatalogError {
    NonStaticOwnedPath,
    OverlappingPaths,
    ReturnPathMismatch,
    TypedFrontierMismatch,
}

pub fn validate_result_claim_catalog<'types, 'returns>(
    declarations: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    catalogue: &[StructuralResultClaimBinding],
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> Result<(), ResultClaimCatalogError> {
    let mut declarations = declarations.collect::<Vec<_>>();
    if declarations.len() > 1 {
        if !declarations.is_sorted_by_key(|row| row.id) {
            declarations.sort_unstable_by_key(|row| row.id);
        }
        if declarations.windows(2).any(|rows| rows[0].id == rows[1].id) {
            return Err(ResultClaimCatalogError::NonStaticOwnedPath);
        }
    }
    let lookup = SortedUniqueDeclarations(&declarations);
    crate::canonical_static_projection(lookup, root, &[])
        .ok_or(ResultClaimCatalogError::NonStaticOwnedPath)?;
    for binding in catalogue {
        crate::canonical_static_projection(lookup, root, &binding.path)
            .ok_or(ResultClaimCatalogError::NonStaticOwnedPath)?;
    }
    if catalogue.len() > 1 {
        let overlaps = if catalogue.len() > 8 {
            let mut sorted: Vec<&[StructuralPathSegment]> = catalogue
                .iter()
                .map(|binding| binding.path.as_slice())
                .collect();
            if !sorted.is_sorted() {
                sorted.sort_unstable();
            }
            sorted.windows(2).any(|pair| pair[1].starts_with(pair[0]))
        } else {
            catalogue.iter().enumerate().any(|(index, binding)| {
                catalogue[index + 1..].iter().any(|other| {
                    binding.path.starts_with(&other.path) || other.path.starts_with(&binding.path)
                })
            })
        };
        if overlaps {
            return Err(ResultClaimCatalogError::OverlappingPaths);
        }
    }
    // This is the guarded type catalogue, not evidence of a selected live
    // case. Every returning edge still proves its own active membership.
    let claim_types = super::owned_structure::ClaimTypes::from_sorted_unique(declarations)
        .map_err(|_| ResultClaimCatalogError::TypedFrontierMismatch)?;
    let expected = super::owned_structure::claim_catalogue(&claim_types, root, catalogue.len())
        .map_err(|_| ResultClaimCatalogError::TypedFrontierMismatch)?;
    if expected.len() != catalogue.len()
        || (!expected
            .iter()
            .zip(catalogue.iter())
            .all(|(expected_path, binding)| *expected_path == binding.path)
            && catalogue
                .iter()
                .any(|binding| expected.binary_search(&binding.path).is_err()))
    {
        return Err(ResultClaimCatalogError::TypedFrontierMismatch);
    }
    matches_paths(
        catalogue.iter().map(|binding| binding.path.as_slice()),
        returns,
    )
    .then_some(())
    .ok_or(ResultClaimCatalogError::ReturnPathMismatch)
}

pub fn result_claim_paths_match_returns<'returns>(
    catalogue: &[Vec<StructuralPathSegment>],
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> bool {
    matches_paths(catalogue.iter().map(Vec::as_slice), returns)
}

fn matches_paths<'catalogue, 'returns>(
    catalogue: impl IntoIterator<Item = &'catalogue [StructuralPathSegment]>,
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> bool {
    let mut catalogue_paths: Vec<(&'catalogue [StructuralPathSegment], bool)> = Vec::new();
    let mut unconditional_count = 0usize;
    for path in catalogue {
        let is_unconditional = !path
            .iter()
            .any(|segment| matches!(segment, StructuralPathSegment::Case(_)));
        catalogue_paths.push((path, is_unconditional));
        if is_unconditional {
            unconditional_count += 1;
        }
    }
    if catalogue_paths.is_empty() {
        return returns.into_iter().all(|bindings| bindings.is_empty());
    }
    if catalogue_paths.len() > 1 && !catalogue_paths.is_sorted_by_key(|&(path, _)| path) {
        catalogue_paths.sort_unstable_by_key(|&(path, _)| path);
    }
    if catalogue_paths
        .windows(2)
        .any(|pair| pair[0].0 == pair[1].0)
    {
        return false;
    }
    let mut seen = vec![false; catalogue_paths.len()];
    for bindings in returns {
        if bindings.len() < unconditional_count
            || bindings.len() > catalogue_paths.len()
            || bindings
                .windows(2)
                .any(|pair| pair[0].claim >= pair[1].claim)
        {
            return false;
        }
        seen.fill(false);
        let mut unconditional_seen = 0usize;
        for binding in bindings {
            let path = binding.path.as_slice();
            let Ok(index) = catalogue_paths.binary_search_by_key(&path, |&(entry, _)| entry) else {
                return false;
            };
            if seen[index] {
                return false;
            }
            seen[index] = true;
            if catalogue_paths[index].1 {
                unconditional_seen += 1;
            }
        }
        if unconditional_seen != unconditional_count {
            return false;
        }
    }
    true
}
