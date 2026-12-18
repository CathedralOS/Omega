// Validation that an owned structural value or decomposed component still holds all required linear claims.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::{LiveClaim, TerminalExecution};
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use terminal_psi::{StructuralMultiplicity, StructuralPathSegment};

// A strict ancestor restores the whole-value lookup even if it is not
// linear. Every overlapping claim otherwise lies under the component, so
// the borrowed paths collected before a blocker remain valid afterwards.
pub(super) fn component_claims<'claims, 'region>(
    place: PlaceId,
    region: &'region [StructuralPathSegment],
    mut prefix: &'region [StructuralPathSegment],
    claims: impl Iterator<Item = &'claims LiveClaim>,
) -> (
    &'region [StructuralPathSegment],
    Vec<&'claims [StructuralPathSegment]>,
) {
    let mut held = Vec::new();
    for claim in claims {
        if claim.place != Some(place) {
            continue;
        }
        let path = claim.path.as_slice();
        if path.len() < prefix.len() && prefix.starts_with(path) {
            prefix = &[];
        }
        if claim.multiplicity == Some(StructuralMultiplicity::Linear)
            && (path.starts_with(region) || region.starts_with(path))
        {
            held.push(path);
        }
    }
    (prefix, held)
}

impl TerminalExecution<'_> {
    pub(crate) fn validate_complete_owned_value_claims(
        &self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        region: &[StructuralPathSegment],
    ) -> Result<(), TerminalInterpretError> {
        let root = self.structural_value(place)?;
        if root.structural_type != structural_type {
            return Err(malformed());
        }
        let types = self.structural_types();
        let roster = self.program.claim_roster().map_err(|reason| {
            TerminalInterpretError::VerifiedOperationContractInvalid { reason }
        })?;
        let lookup = |identity| types.get(&identity);
        let claim_types =
            terminal_semantics::owned_structure::ClaimTypes::prepared(&lookup, &roster);
        // A complete pattern leaves each component in the same storage.
        // Check the live component covering this projection; its ended
        // wrapper no longer supplies a whole-value claim.
        let component = self
            .live_affine_frontier
            .range(super::affine_frontier::frontier_place_start(place)..)
            .take_while(|entry| entry.place == place)
            .find(|entry| region.starts_with(&entry.path));
        let (prefix, mut held) = component_claims(
            place,
            region,
            component.map_or(&[], |entry| entry.path.as_slice()),
            self.live_claims.values(),
        );
        let selected = super::resolve_structural_path_type(&types, structural_type, prefix)?;
        terminal_semantics::owned_structure::validate_complete_component_claims(
            &claim_types,
            selected,
            prefix,
            region,
            &mut held,
            &|path| self.stored_case_at_value(root, path),
        )
        .map_err(|reason| TerminalInterpretError::VerifiedOperationContractInvalid { reason })
    }
}
