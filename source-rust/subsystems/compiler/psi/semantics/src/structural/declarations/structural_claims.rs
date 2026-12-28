// Validates structural result claim catalogs against the typed owned frontier and checks that every
// normal return covers required claim paths.

use super::primitive_place::static_projection_tip;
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
    static_projection_tip(declarations.clone(), root, left)?;
    static_projection_tip(declarations, root, right)?;
    Some(left.starts_with(right) || right.starts_with(left))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResultClaimCatalogError {
    NonStaticOwnedPath, // A catalog path is not a valid static projection, or type declarations repeat an ID.
    OverlappingPaths,   // One catalog path is a prefix of another.
    ReturnPathMismatch, // Some normal return omits a required path, duplicates a path, or breaks claim order.
    TypedFrontierMismatch, // The catalog paths do not equal the type's expected owned-claim frontier.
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
    static_projection_tip(lookup, root, &[]).ok_or(ResultClaimCatalogError::NonStaticOwnedPath)?;
    for binding in catalogue {
        static_projection_tip(lookup, root, &binding.path)
            .ok_or(ResultClaimCatalogError::NonStaticOwnedPath)?;
    }
    // A prefix immediately precedes its first descendant in sorted order.
    let ordered = catalogue.is_sorted_by(|left, right| left.path <= right.path);
    let overlaps = if ordered {
        catalogue
            .windows(2)
            .any(|pair| pair[1].path.starts_with(&pair[0].path))
    } else if catalogue.len() <= 8 {
        catalogue.iter().enumerate().any(|(index, binding)| {
            catalogue[index + 1..].iter().any(|other| {
                binding.path.starts_with(&other.path) || other.path.starts_with(&binding.path)
            })
        })
    } else {
        let mut sorted: Vec<_> = catalogue
            .iter()
            .map(|binding| binding.path.as_ref())
            .collect();
        sorted.sort_unstable();
        sorted.windows(2).any(|pair| pair[1].starts_with(pair[0]))
    };
    if overlaps {
        return Err(ResultClaimCatalogError::OverlappingPaths);
    }
    // This is the guarded type catalogue, not evidence of a selected live
    // case. Every returning edge still proves its own active membership.
    let claim_types = super::owned_structure::ClaimTypes::from_sorted_unique(declarations)
        .map_err(|_| ResultClaimCatalogError::TypedFrontierMismatch)?;
    let expected = super::owned_structure::claim_catalogue(&claim_types, root, catalogue.len())
        .map_err(|_| ResultClaimCatalogError::TypedFrontierMismatch)?;
    let mut paths = catalogue.iter().map(|binding| binding.path.as_ref());
    let matches_frontier = if ordered {
        paths.eq(expected.iter().map(Vec::as_slice))
    } else {
        expected.len() == catalogue.len()
            && paths.all(|path| {
                expected
                    .binary_search_by(|candidate| candidate.as_slice().cmp(path))
                    .is_ok()
            })
    };
    if !matches_frontier {
        return Err(ResultClaimCatalogError::TypedFrontierMismatch);
    }
    // The typed catalogue is already sorted and proven to describe exactly
    // these paths. Reuse it even when the bindings arrive in claim ID order.
    matches_ordered_paths(&expected, Vec::as_slice, returns)
        .then_some(())
        .ok_or(ResultClaimCatalogError::ReturnPathMismatch)
}

pub fn validate_result_claim_catalog_in<'returns>(
    analyses: &crate::ModuleAnalyses<'_>,
    root: StructuralTypeId,
    catalogue: &[StructuralResultClaimBinding],
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> Result<(), ResultClaimCatalogError> {
    let types = analyses.types();
    static_projection_tip(types, root, &[]).ok_or(ResultClaimCatalogError::NonStaticOwnedPath)?;
    for binding in catalogue {
        static_projection_tip(types, root, &binding.path)
            .ok_or(ResultClaimCatalogError::NonStaticOwnedPath)?;
    }
    // A prefix immediately precedes its first descendant in sorted order.
    let ordered = catalogue.is_sorted_by(|left, right| left.path <= right.path);
    let overlaps = if ordered {
        catalogue
            .windows(2)
            .any(|pair| pair[1].path.starts_with(&pair[0].path))
    } else if catalogue.len() <= 8 {
        catalogue.iter().enumerate().any(|(index, binding)| {
            catalogue[index + 1..].iter().any(|other| {
                binding.path.starts_with(&other.path) || other.path.starts_with(&binding.path)
            })
        })
    } else {
        let mut sorted: Vec<_> = catalogue
            .iter()
            .map(|binding| binding.path.as_ref())
            .collect();
        sorted.sort_unstable();
        sorted.windows(2).any(|pair| pair[1].starts_with(pair[0]))
    };
    if overlaps {
        return Err(ResultClaimCatalogError::OverlappingPaths);
    }
    let roster = analyses
        .claim_roster()
        .map_err(|()| ResultClaimCatalogError::TypedFrontierMismatch)?;
    let lookup = |id| <&_ as crate::StructuralDeclarations<'_>>::unique(&types, id);
    let claim_types = super::owned_structure::ClaimTypes::prepared(&lookup, roster);
    let expected = super::owned_structure::claim_catalogue(&claim_types, root, catalogue.len())
        .map_err(|_| ResultClaimCatalogError::TypedFrontierMismatch)?;
    let mut paths = catalogue.iter().map(|binding| binding.path.as_ref());
    let matches_frontier = if ordered {
        paths.eq(expected.iter().map(Vec::as_slice))
    } else {
        expected.len() == catalogue.len()
            && paths.all(|path| {
                expected
                    .binary_search_by(|candidate| candidate.as_slice().cmp(path))
                    .is_ok()
            })
    };
    if !matches_frontier {
        return Err(ResultClaimCatalogError::TypedFrontierMismatch);
    }
    matches_ordered_paths(&expected, Vec::as_slice, returns)
        .then_some(())
        .ok_or(ResultClaimCatalogError::ReturnPathMismatch)
}

pub fn result_claim_paths_match_returns<'returns, P: AsRef<[StructuralPathSegment]>>(
    catalogue: &[P],
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> bool {
    matches_paths(catalogue, AsRef::as_ref, returns)
}

/// Caller and provider claim identities are local to their own machines.
/// Borrow the caller's paths directly, independent of its claim numbering.
pub fn result_claim_bindings_match_returns<'returns>(
    catalogue: &[StructuralResultClaimBinding],
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> bool {
    matches_paths(catalogue, |binding| binding.path.as_ref(), returns)
}

fn matches_paths<'returns, Entry>(
    catalogue: &[Entry],
    path_of: impl Fn(&Entry) -> &[StructuralPathSegment],
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> bool {
    if catalogue.is_sorted_by(|left, right| path_of(left) < path_of(right)) {
        return matches_ordered_paths(catalogue, path_of, returns);
    }
    let mut sorted: Vec<_> = catalogue.iter().map(path_of).collect();
    sorted.sort_unstable();
    if sorted.windows(2).any(|pair| pair[0] == pair[1]) {
        return false;
    }
    matches_ordered_paths(&sorted, |path| path, returns)
}

#[derive(Clone, Copy, Default)]
struct ClaimCoverage {
    required: u64, // Bitmask of non-case catalogue paths every normal return must supply.
    seen: u64, // Bitmask of catalogue paths observed in the current return; cleared after each return.
}

fn claims_increasing(bindings: &[StructuralResultClaimBinding]) -> bool {
    bindings.is_sorted_by(|left, right| left.claim < right.claim)
}

// Both callers supply strictly increasing, unique catalogue paths.
fn matches_ordered_paths<'returns, Entry>(
    catalogue: &[Entry],
    path_of: impl Fn(&Entry) -> &[StructuralPathSegment],
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> bool {
    // A complete return in catalogue order covers each path exactly once.
    // Only prepare coverage masks if some return needs a membership lookup.
    let mut remaining = returns
        .into_iter()
        .filter(|bindings| {
            bindings.len() != catalogue.len()
                || !bindings
                    .iter()
                    .map(|binding| binding.path.as_ref())
                    .eq(catalogue.iter().map(&path_of))
                || !claims_increasing(bindings)
        })
        .peekable();
    if remaining.peek().is_none() {
        return true;
    }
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
        if !path
            .iter()
            .any(|segment| matches!(segment, StructuralPathSegment::Case(_)))
        {
            coverage[index / 64].required |= 1u64 << (index % 64);
            required_count += 1;
        }
    }
    for bindings in remaining {
        if bindings.len() < required_count
            || bindings.len() > catalogue.len()
            || !claims_increasing(bindings)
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
