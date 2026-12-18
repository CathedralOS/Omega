// Structural call formal descriptors and canonical call-target identities (`Machine` or indirect `Callable`).

use semantic_vocabulary::{MachineId, ScalarType, StructuralDomainId, StructuralTypeId, ValueId};
use terminal_psi::{
    StructuralAccess, StructuralMultiplicity,
    StructuralParameterDeclaration as ParameterDeclaration, StructuralPathQualification,
};

#[derive(Debug, Clone, Copy)]
pub struct StructuralCallFormal<'declaration> {
    pub position: u32,
    pub structural_type: StructuralTypeId,
    pub multiplicity: StructuralMultiplicity,
    pub access: StructuralAccess,
    pub qualifications: &'declaration [StructuralDomainId],
    pub projected_qualifications: &'declaration [StructuralPathQualification],
    pub additional_input_qualifications: &'declaration [StructuralPathQualification],
}

impl<'declaration> From<&'declaration ParameterDeclaration> for StructuralCallFormal<'declaration> {
    fn from(parameter: &'declaration ParameterDeclaration) -> Self {
        Self {
            position: parameter.position,
            structural_type: parameter.structural_type,
            multiplicity: parameter.multiplicity,
            access: parameter.access,
            qualifications: &parameter.qualifications,
            projected_qualifications: &parameter.projected_qualifications,
            additional_input_qualifications: &parameter.additional_input_qualifications,
        }
    }
}

impl<'declaration> From<&StructuralCallFormal<'declaration>>
    for StructuralCallFormal<'declaration>
{
    fn from(parameter: &StructuralCallFormal<'declaration>) -> Self {
        *parameter
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AbstractCallTarget {
    Machine(MachineId),
    Callable {
        callee: ValueId,
        contract: semantic_vocabulary::CallableContractId,
    },
}

impl AbstractCallTarget {
    #[inline]
    pub const fn machine(self) -> Option<MachineId> {
        match self {
            Self::Machine(machine) => Some(machine),
            Self::Callable { .. } => None,
        }
    }

    #[inline]
    pub const fn selector(self) -> Option<ValueId> {
        match self {
            Self::Machine(_) => None,
            Self::Callable { callee, .. } => Some(callee),
        }
    }

    #[inline]
    pub const fn operand_type(self) -> Option<ScalarType> {
        match self {
            Self::Machine(_) => None,
            Self::Callable { contract, .. } => Some(ScalarType::Callable(contract)),
        }
    }

    // Tag byte `0` = direct machine, `2` = indirect callable (tag `1` is reserved/retired).
    pub fn canonical_bytes(self) -> Vec<u8> {
        match self {
            Self::Machine(machine) => {
                let mut bytes = [0u8; 9];
                bytes[0] = 0;
                bytes[1..9].copy_from_slice(&machine.get().to_le_bytes());
                bytes.to_vec()
            }
            Self::Callable { callee, contract } => {
                let mut bytes = [0u8; 17];
                bytes[0] = 2;
                bytes[1..9].copy_from_slice(&callee.get().to_le_bytes());
                bytes[9..17].copy_from_slice(&contract.get().to_le_bytes());
                bytes.to_vec()
            }
        }
    }

    /// Share the target's tagged identity without allocating at each hash pass.
    #[inline]
    pub fn visit_canonical_bytes(self, mut emit: impl FnMut(&[u8])) {
        match self {
            Self::Machine(machine) => {
                emit(&[0]);
                emit(&machine.get().to_le_bytes());
            }
            Self::Callable { callee, contract } => {
                emit(&[2]);
                emit(&callee.get().to_le_bytes());
                emit(&contract.get().to_le_bytes());
            }
        }
    }
}

impl From<MachineId> for AbstractCallTarget {
    fn from(machine: MachineId) -> Self {
        Self::Machine(machine)
    }
}
