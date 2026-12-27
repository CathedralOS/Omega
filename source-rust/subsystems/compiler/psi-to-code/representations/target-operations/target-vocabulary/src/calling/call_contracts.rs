// Structural call contracts (`LegalizedStructuralContract`, `LegalizedCallUnitParameter`) and
// claim-completion-only boundary settlements carried unchanged across native forms.

use crate::ClaimCompletionOnlyRealization;
use crate::ProviderExecutionBinding;
use operation_evidence::completion_claims::CompletionClaimSource;
use operation_evidence::provenance::EffectLink;
use operation_evidence::provenance::OwnershipEvent;
use operation_evidence::provenance::WorkSettlement;
use semantic_vocabulary::BoundaryMachineId;
use semantic_vocabulary::OperationId;
use semantic_vocabulary::ServiceId;
use terminal_psi::CompletionReceipt;
use terminal_psi::EntryClaim;
use terminal_psi::StructuralArgument;
use terminal_psi::StructuralParameterDeclaration;
use terminal_psi::StructuralPlaceDeclaration;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedStructuralContract {
    pub result: Option<terminal_psi::StructuralResultDeclaration>,
    pub structural_types: structural_storage::structural_type_catalog::StructuralTypeCatalog,
    pub parameters: Vec<LegalizedCallUnitParameter>,
    pub structural_places: Vec<StructuralPlaceDeclaration>,
    pub entry_claims: Vec<EntryClaim>,
    pub block_entry_claims: Vec<EntryClaim>,
    pub published_service_ceiling: Vec<ServiceId>,
}

impl LegalizedStructuralContract {
    pub fn structural_place(
        &self,
        place: semantic_vocabulary::PlaceId,
    ) -> Option<&StructuralPlaceDeclaration> {
        // PlaceIds are 1-based and usually dense, so probe `id - 1` before binary search or scan.
        if let Some(place_index) = usize::try_from(place.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && let Some(row) = self.structural_places.get(place_index)
            && row.id == place
        {
            return Some(row);
        }
        if self.structural_places.len() > 4 && self.structural_places.is_sorted_by_key(|row| row.id)
        {
            return self
                .structural_places
                .binary_search_by_key(&place, |row| row.id)
                .ok()
                .map(|place_position| &self.structural_places[place_position]);
        }
        self.structural_places.iter().find(|row| row.id == place)
    }

    pub fn structural_type(
        &self,
        id: semantic_vocabulary::StructuralTypeId,
    ) -> Option<&terminal_psi::StructuralTypeDeclaration> {
        let declarations = self.structural_types.as_slice();
        if let Some(type_index) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && let Some(declaration) = declarations.get(type_index)
            && declaration.id == id
        {
            return Some(declaration);
        }
        if declarations.len() > 4 && declarations.is_sorted_by_key(|declaration| declaration.id) {
            return declarations
                .binary_search_by_key(&id, |declaration| declaration.id)
                .ok()
                .map(|declaration_position| &declarations[declaration_position]);
        }
        declarations.iter().find(|declaration| declaration.id == id)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedBoundarySettlement {
    pub operation: OperationId,
    pub boundary: BoundaryMachineId,
    pub provider_execution: ProviderExecutionBinding,
    pub realization: ClaimCompletionOnlyRealization,
    pub arguments: std::sync::Arc<[StructuralArgument]>,
    pub completion_claim_sources: std::sync::Arc<[CompletionClaimSource]>,
    pub completion_receipts: std::sync::Arc<[CompletionReceipt]>,
    pub work: std::sync::Arc<[WorkSettlement]>,
    pub effect: EffectLink,
    pub ownership: std::sync::Arc<[OwnershipEvent]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedCallUnitParameter {
    pub semantic: StructuralParameterDeclaration,
    pub target: crate::TargetStructuralParameter,
}
