// Support module for `abstract_lowering::selected_input`: defines `ArtifactLoweringError` for target-context checks, access-view establishment validation, and operation lowering failures.

use crate::abstract_lowering::operations::LoweringError;

#[derive(Debug)]
pub enum ArtifactLoweringError {
    #[cfg(test)]
    TargetSelectionRequired,
    TargetContext(std::sync::Arc<str>),
    AccessViewInputsRequireCustodyLowering,
    AccessViewEstablishmentUnexpected {
        machine: semantic_vocabulary::MachineId,
        position: u32,
    },
    AccessViewEstablishmentDuplicate {
        machine: semantic_vocabulary::MachineId,
        position: u32,
    },
    AccessViewEstablishmentQualificationsNonCanonical,
    AccessViewEstablishmentBackingUndeclared(semantic_vocabulary::StructuralTypeId),
    AccessViewEstablishmentRangeUnresolved,
    AccessViewEstablishmentQualificationUndeclared(semantic_vocabulary::StructuralDomainId),
    AccessViewEstablishmentQualificationCarrier(semantic_vocabulary::StructuralDomainId),
    AccessViewEstablishmentAliasing(u64), // Colliding referent `opaque_identity`.
    Lowering(LoweringError),
}

impl std::fmt::Display for ArtifactLoweringError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::TargetContext(reason) => formatter.write_str(reason),
            Self::Lowering(error) => write!(formatter, "{error}"),
            Self::AccessViewEstablishmentUnexpected { machine, position } => {
                write!(
                    formatter,
                    "unexpected access view at {machine:?} input {position}"
                )
            }
            Self::AccessViewEstablishmentDuplicate { machine, position } => {
                write!(
                    formatter,
                    "duplicate access view at {machine:?} input {position}"
                )
            }
            Self::AccessViewEstablishmentBackingUndeclared(ty) => {
                write!(formatter, "access view backing type {ty:?} is undeclared")
            }
            Self::AccessViewEstablishmentQualificationUndeclared(domain) => {
                write!(
                    formatter,
                    "access view qualification {domain:?} is undeclared"
                )
            }
            Self::AccessViewEstablishmentQualificationCarrier(domain) => {
                write!(
                    formatter,
                    "access view qualification {domain:?} has a different carrier"
                )
            }
            Self::AccessViewEstablishmentAliasing(identity) => {
                write!(
                    formatter,
                    "exclusive access views overlap on referent {identity}"
                )
            }
            Self::AccessViewInputsRequireCustodyLowering => {
                formatter.write_str("entry access view requires checked custody")
            }
            Self::AccessViewEstablishmentQualificationsNonCanonical => {
                formatter.write_str("access view qualifications are noncanonical")
            }
            Self::AccessViewEstablishmentRangeUnresolved => {
                formatter.write_str("access view range is unresolved")
            }
            #[cfg(test)]
            Self::TargetSelectionRequired => {
                formatter.write_str("a default machine entry is required")
            }
        }
    }
}

impl std::error::Error for ArtifactLoweringError {}
