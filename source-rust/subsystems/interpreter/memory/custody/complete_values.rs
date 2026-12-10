use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use terminal_psi::{StructuralMultiplicity, StructuralPathSegment};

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
        let prefix = component
            .filter(|entry| {
                !self.live_claims.values().any(|claim| {
                    claim.place == Some(place)
                        && entry.path.starts_with(&claim.path)
                        && entry.path != claim.path
                })
            })
            .map_or(&[][..], |entry| entry.path.as_slice());
        let selected = super::resolve_structural_path_type(&types, structural_type, prefix)?;
        terminal_semantics::owned_structure::validate_complete_claim_frontier(
            &claim_types,
            selected,
            &region[prefix.len()..],
            self.live_claims.values().filter_map(|claim| {
                (claim.place == Some(place)
                    && claim.multiplicity == Some(StructuralMultiplicity::Linear))
                .then(|| claim.path.strip_prefix(prefix))
                .flatten()
            }),
            &|path, case| {
                if prefix.is_empty() {
                    self.stored_case_at_value(root, path) == Some(case)
                } else {
                    let mut original = Vec::with_capacity(prefix.len() + path.len());
                    original.extend_from_slice(prefix);
                    original.extend_from_slice(path);
                    self.stored_case_at_value(root, &original) == Some(case)
                }
            },
        )
        .map_err(|reason| TerminalInterpretError::VerifiedOperationContractInvalid { reason })
    }
}
