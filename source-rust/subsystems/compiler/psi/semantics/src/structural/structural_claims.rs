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
    matches_paths(catalogue, |binding| &binding.path, returns)
        .then_some(())
        .ok_or(ResultClaimCatalogError::ReturnPathMismatch)
}

pub fn result_claim_paths_match_returns<'returns>(
    catalogue: &[Vec<StructuralPathSegment>],
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> bool {
    matches_paths(catalogue, Vec::as_slice, returns)
}

fn matches_paths<'returns, Entry>(
    catalogue: &[Entry],
    path_of: impl Fn(&Entry) -> &[StructuralPathSegment],
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> bool {
    if catalogue.is_empty() {
        return returns.into_iter().all(|bindings| bindings.is_empty());
    }
    if catalogue.is_sorted_by(|left, right| path_of(left) <= path_of(right)) {
        return matches_ordered_paths(catalogue, path_of, returns);
    }
    let mut sorted: Vec<_> = catalogue.iter().map(path_of).collect();
    sorted.sort_unstable();
    matches_ordered_paths(&sorted, |path| path, returns)
}

#[derive(Clone, Copy, Default)]
struct ClaimCoverage {
    required: u64,
    seen: u64,
}

fn matches_ordered_paths<'returns, Entry>(
    catalogue: &[Entry],
    path_of: impl Fn(&Entry) -> &[StructuralPathSegment],
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> bool {
    // Keep one word pair inline. Wider catalogues share one allocation
    // across all returns, with one bit per path in each mask.
    let mut inline = ClaimCoverage::default();
    let mut wide;
    let coverage = if catalogue.len() <= 64 {
        std::slice::from_mut(&mut inline)
    } else {
        wide = vec![ClaimCoverage::default(); catalogue.len().div_ceil(64)];
        wide.as_mut_slice()
    };
    let mut required_count = 0;
    for (index, entry) in catalogue.iter().enumerate() {
        let path = path_of(entry);
        if index > 0 && path == path_of(&catalogue[index - 1]) {
            return false;
        }
        if !path
            .iter()
            .any(|segment| matches!(segment, StructuralPathSegment::Case(_)))
        {
            coverage[index / 64].required |= 1u64 << (index % 64);
            required_count += 1;
        }
    }
    for bindings in returns {
        if bindings.len() < required_count
            || bindings.len() > catalogue.len()
            || bindings
                .windows(2)
                .any(|pair| pair[0].claim >= pair[1].claim)
        {
            return false;
        }
        for binding in bindings {
            let Ok(index) = catalogue.binary_search_by(|entry| path_of(entry).cmp(&binding.path))
            else {
                return false;
            };
            let word = &mut coverage[index / 64];
            let bit = 1u64 << (index % 64);
            if word.seen & bit != 0 {
                return false;
            }
            word.seen |= bit;
        }
        for word in &mut *coverage {
            if word.seen & word.required != word.required {
                return false;
            }
            word.seen = 0;
        }
    }
    true
}
