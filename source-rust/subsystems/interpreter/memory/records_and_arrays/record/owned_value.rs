use super::storage::{ConstructorStorage, ConstructorValue};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::StructuralTypeId;
use std::collections::BTreeSet;
use terminal_psi::{
    StructuralAccess, StructuralAffineDiscard, StructuralArgument, StructuralMultiplicity,
    StructuralOperationResult, StructuralPathSegment, StructuralResultClaimBinding,
};

pub(crate) struct StagedOwnedValue {
    pub(crate) value: TerminalStructuralValue,
    pub(crate) storage: ConstructorStorage,
    pub(crate) vacant_fields: Vec<Vec<StructuralPathSegment>>,
    pub(crate) claim_paths: Vec<Vec<StructuralPathSegment>>,
    pub(crate) affine_regions: Vec<OwnedAffineRegion>,
}

pub(crate) struct OwnedAffineRegion {
    pub(crate) path: Vec<StructuralPathSegment>,
    pub(crate) structural_type: StructuralTypeId,
}

impl TerminalExecution<'_> {
    pub(crate) fn stage_owned_value(
        &self,
        source: &StructuralArgument,
        structural_type: StructuralTypeId,
        multiplicity: StructuralMultiplicity,
        identity_cursor: &mut Option<u64>,
    ) -> Result<StagedOwnedValue, TerminalInterpretError> {
        self.stage_owned_value_for_move(
            source,
            structural_type,
            multiplicity,
            identity_cursor,
            None,
        )
    }

    pub(crate) fn stage_owned_value_for_move(
        &self,
        source: &StructuralArgument,
        structural_type: StructuralTypeId,
        multiplicity: StructuralMultiplicity,
        identity_cursor: &mut Option<u64>,
        operation: Option<&terminal_psi::Operation>,
    ) -> Result<StagedOwnedValue, TerminalInterpretError> {
        if source.access != StructuralAccess::Owned {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let child = ConstructorValue::resolve(self, source)?;
        let (whole, projected) = child.memberships();
        let (qualifications, projected_qualifications) =
            if child.structural_type() == structural_type {
                (whole.to_vec(), projected.to_vec())
            } else {
                let operation = operation.ok_or_else(malformed)?;
                let machine = self.program.verified_machine(self.current_machine)?;
                let public = terminal_semantics::structural_qualifications::Memberships {
                    whole: whole.to_vec(),
                    projected: projected.to_vec(),
                };
                let result = operation.result.structural().ok_or_else(malformed)?;
                if result.structural_type != structural_type
                    || !self.program.package_sites()?.moved_owner_carries(
                        &self.program.catalogs,
                        machine,
                        operation,
                        child.structural_type(),
                        &public,
                    )
                {
                    return Err(malformed());
                }
                (
                    result.qualifications.clone(),
                    result.projected_qualifications.clone(),
                )
            };
        if let ConstructorValue::Access(value) = &child
            && crate::engine::custody::has_live_loan(self.reference_referents.as_map(), value)
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "owned value cannot transfer while its storage is borrowed",
            ));
        }
        let claims = crate::engine::custody::projected_ownership_claims(&self.live_claims, source)?;
        let claim_paths = claims
            .iter()
            .map(|(_, claim)| claim.path.clone())
            .collect::<Vec<_>>();
        let retained = TerminalStructuralValue {
            opaque_identity: self
                .local_structural_identities
                .allocate_staged(identity_cursor)?,
            structural_type,
            qualifications,
            projected_qualifications,
            path: Vec::new(),
        };
        let frontier_start = StructuralAffineDiscard {
            place: source.place,
            path: Vec::new(),
            structural_type: StructuralTypeId::new(1).expect("1 is nonzero"),
        };
        let transfers_custody = !claims.is_empty()
            || self
                .live_affine_frontier
                .range(frontier_start..)
                .take_while(|region| region.place == source.place)
                .any(|region| {
                    terminal_semantics::structural_paths_may_overlap(&region.path, &source.path)
                });
        if multiplicity != StructuralMultiplicity::Unrestricted && !transfers_custody {
            return Err(TerminalInterpretError::AffineFrontierMismatch);
        }
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        storage.stage(
            self,
            source,
            &child,
            &StructuralRuntimePlace::from(&retained),
            transfers_custody,
        )?;

        let expected = StructuralOperationResult {
            place: source.place,
            structural_type,
            multiplicity,
            qualifications: retained.qualifications.clone(),
            projected_qualifications: retained.projected_qualifications.clone(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: claims
                .into_iter()
                .map(|(identity, claim)| StructuralResultClaimBinding {
                    claim: identity,
                    path: claim.path,
                })
                .collect(),
        };
        let membership = |region: &StructuralAffineDiscard| {
            storage.case_at_projection(self, &retained, &region.path)
        };
        let mut frontier = BTreeSet::new();
        self.stage_result_affine_frontier(&expected, &mut frontier, &membership)?;
        self.validate_transferred_affine_complement(source, &expected, &frontier, &membership)?;
        let affine_regions = frontier
            .into_iter()
            .map(|region| OwnedAffineRegion {
                path: region.path,
                structural_type: region.structural_type,
            })
            .collect();

        Ok(StagedOwnedValue {
            value: retained,
            storage,
            vacant_fields: Vec::new(),
            claim_paths,
            affine_regions,
        })
    }
}
