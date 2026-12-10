#![forbid(unsafe_code)]

/*
Each native compilation target needs a concrete operation-level representation that joins portable
Terminal Psi semantics to target ABI placements, calling plans, and admitted boundary realizations
before instruction selection. We expose `TargetOperationPlan` and its subordinate call,
control-flow, boundary, operation, value, storage, and provenance vocabularies as the canonical
target-operations representation.
*/

/*
Joining target ABI facts to semantic operation and value identities at the plan root ensures that
legalization, register home assignment, and instruction selection can verify boundary and call
contracts without re-running provider admission or structural layout derivation.
*/

/*
Subordinate modules own call contracts (`calls`), block control graphs (`control_flow`), terminal
provenance (`provenance`), boundary realizations (`boundary`), ordered unit operations
(`operations`), value expressions (`values`), and durable home requirements (`storage`).
*/

use semantic_vocabulary::MachineId;
use target::NativeTarget;
use terminal_psi::TerminalPsiIdentity;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetOperationPlan {
    pub psi: TerminalPsiIdentity,
    pub target: NativeTarget,
    /// Selected deployment identity; native geometry alone cannot authorize platform services.
    /// Geometry-only inputs may omit it, but cannot use deployment-specific operations.
    pub profile: Option<target::TargetProfile>,
    pub entry: MachineId,
    pub functions: Vec<TargetFunction>,
    pub native_callback_arguments: Vec<TargetNativeCallbackArgument>, // Admission-retained callback custody rows joined to their registrar by Terminal operation and entry plan.
    pub borrowed_storage_layouts: runtime_abi::NativeBorrowedStorageLayouts, // Native storage geometry of borrowed boundary inputs and owned roots reached by foreign calls.
    pub publication: target_vocabulary::NativePublicationFacts,
    pub proved_value_ranges: operation_evidence::value_ranges::ProvedValueRanges,
}

impl TargetOperationPlan {
    pub fn function(&self, machine: MachineId) -> Option<&TargetFunction> {
        self.functions
            .iter()
            .find(|function| function.machine == machine)
    }
}

pub use target_vocabulary::*;
pub use target_vocabulary::{boundary, calls, provenance, storage, values};

pub mod control_flow;
pub use control_flow::{
    TargetControlBlock, TargetControlCasePayload, TargetControlCaseSuccessor, TargetControlGraph,
    TargetControlSuccessor, TargetControlTerminator, TargetFunction, TargetOperationMetadata,
    TargetPrivilegeExitRegisters, TargetScalarBlockParameter, TargetStructuralCaseSource,
    TargetStructuralContract, TargetStructuralReturnSource,
};
pub mod operations;
pub use operations::{TargetInstruction, TargetInstructionSource, TargetUnitOperation};

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::ValueShape;
    use semantic_vocabulary::{OperationId, PlaceId, StructuralTypeId};
    use terminal_psi::{StructuralMultiplicity, StructuralOperationResult};

    fn sample_home(operation: u64, place: u64, ty: u64) -> TargetStructuralHomeRequirement {
        TargetStructuralHomeRequirement {
            origin: TargetStructuralHomeOrigin::OperationResult {
                operation: OperationId::new(operation).unwrap(),
                result: StructuralOperationResult {
                    place: PlaceId::new(place).unwrap(),
                    structural_type: StructuralTypeId::new(ty).unwrap(),
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                },
            },
            layout: TargetStructuralHomeLayout::Aggregate(ValueShape::integer(8, 8)),
        }
    }

    #[test]
    fn structural_result_checks_matching_operation_and_case_source_accessors() {
        let op12 = OperationId::new(12).unwrap();
        let place500 = PlaceId::new(500).unwrap();
        let ty77 = StructuralTypeId::new(77).unwrap();

        let matching = TargetUnitOperation::EstablishZeroedStructural {
            psi_operation: op12,
            result_home: sample_home(12, 500, 77),
        };
        assert_eq!(matching.installation_operation(), None);
        let (op_id, result) = matching.structural_result().expect("matching producer");
        assert_eq!(op_id, op12);
        assert_eq!(result.place, place500);

        let mismatched = TargetUnitOperation::EstablishZeroedStructural {
            psi_operation: op12,
            result_home: sample_home(99, 501, 78),
        };
        assert!(mismatched.structural_result_home().is_some());
        assert!(mismatched.structural_result().is_none());

        let case_src = TargetStructuralCaseSource::Home(sample_home(12, 500, 77));
        assert_eq!(case_src.place(), place500);
        assert_eq!(case_src.structural_type(), ty77);
    }
}
