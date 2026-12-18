// Support module defining one scalar field initializer inside an `EstablishScalarCase` operation.

use semantic_vocabulary::{ObligationId, StructuralFieldId, ValueId};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ScalarCaseField {
    pub field: StructuralFieldId,
    pub value: ValueId,
    pub range_obligation: Option<ObligationId>, // Present when the field's scalar type carries a range/refinement obligation.
}
