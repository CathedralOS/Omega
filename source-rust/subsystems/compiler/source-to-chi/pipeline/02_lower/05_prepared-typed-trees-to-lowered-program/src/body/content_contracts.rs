// We represent normal-return content postconditions (`ContentEquation` and `ProjectedContent`) before the module assigns final projection IDs to domain declarations.
use super::DomainInstance;
use semantic_vocabulary::StructuralTypeId;
/// A guarantee over qualified structural places. The checked domain catalogue
/// assigns each projection its module identity after reading every declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContentEquation {
    pub algebra: semantic_vocabulary::ContentAlgebra,
    pub left: ProjectedContent,
    pub right: ProjectedContent,
    pub text: crate::ClauseText,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProjectedContent {
    Projection {
        domain: DomainInstance,
        carrier: StructuralTypeId,
        expression: semantic_vocabulary::ContentProjectionExpression,
        subject: semantic_vocabulary::ContentStructuralPlace,
    },
    Separate(std::sync::Arc<[Self]>),
}
