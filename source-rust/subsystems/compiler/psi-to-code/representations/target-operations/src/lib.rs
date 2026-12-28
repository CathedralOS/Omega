#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// `TargetOperationPlan` is the target-lowered operation IR between Terminal Psi admission and
// instruction selection. Each plan pairs a portable `TerminalPsiIdentity` and `NativeTarget` with
// per-function control graphs whose calls, boundary settlements, and structural homes already carry
// evaluated ABI placements, calling plans, and admitted provider bindings. Downstream legalization,
// home assignment, and instruction selection consume these joined facts directly instead of
// re-running provider admission or re-deriving structural layouts. Subordinate modules split the
// vocabulary by responsibility: `control_flow` owns function and block graphs, `operations` owns
// ordered nonterminal instructions, and `target_vocabulary` (re-exported here) supplies `calls`,
// `boundary`, `provenance`, `storage`, and `values`.

// Scope boundary: a `TargetOperationPlan` commits to ABI geometry, calling plans, and admitted
// boundary realizations, but it does not assign physical registers, stack frame offsets, or
// machine instructions; those belong to legalization and instruction selection.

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
    pub place_facts: std::sync::Arc<
        [(
            MachineId,
            std::sync::Arc<[operation_operands::place_facts::PlaceFact]>,
        )],
    >,
    pub inlined_origins: std::sync::Arc<
        [(
            MachineId,
            operation_operands::place_facts::InlinedProvenanceOrigins,
        )],
    >,
}

impl TargetOperationPlan {
    pub fn inlined_origins_for(
        &self,
        machine: MachineId,
    ) -> Option<&operation_operands::place_facts::InlinedProvenanceOrigins> {
        self.inlined_origins
            .binary_search_by_key(&machine, |(id, _)| *id)
            .ok()
            .map(|index| &self.inlined_origins[index].1)
    }

    pub fn function(&self, machine: MachineId) -> Option<&TargetFunction> {
        // MachineIds are 1-based and dense in the common case, so probe `machine - 1` first
        // before falling back to binary search (when sorted) or a linear scan.
        let probe = machine.get().saturating_sub(1) as usize;
        if let Some(function) = self.functions.get(probe)
            && function.machine == machine
        {
            return Some(function);
        }
        if self.functions.len() > 4 && self.functions.is_sorted_by_key(|function| function.machine)
        {
            return self
                .functions
                .binary_search_by_key(&machine, |function| function.machine)
                .ok()
                .map(|function_position| &self.functions[function_position]);
        }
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

    fn sample_home(
        operation: u64,
        place: u64,
        structural_type: u64,
    ) -> TargetStructuralHomeRequirement {
        TargetStructuralHomeRequirement {
            origin: TargetStructuralHomeOrigin::OperationResult {
                operation: OperationId::new(operation).unwrap(),
                result: StructuralOperationResult {
                    place: PlaceId::new(place).unwrap(),
                    structural_type: StructuralTypeId::new(structural_type).unwrap(),
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                    qualification_establishments: Vec::new().into(),
                    claims: Vec::new().into(),
                },
            },
            layout: TargetStructuralHomeLayout::Aggregate(ValueShape::integer(8, 8)),
        }
    }

    #[test]
    fn structural_result_checks_matching_operation_and_case_source_accessors() {
        let producer = OperationId::new(12).unwrap();
        let place = PlaceId::new(500).unwrap();
        let structural_type = StructuralTypeId::new(77).unwrap();

        let matching = TargetUnitOperation::EstablishZeroedStructural {
            psi_operation: producer,
            result_home: sample_home(12, 500, 77),
        };
        assert_eq!(matching.installation_operation(), None);
        let (operation, result) = matching.structural_result().expect("matching producer");
        assert_eq!(operation, producer);
        assert_eq!(result.place, place);

        let mismatched = TargetUnitOperation::EstablishZeroedStructural {
            psi_operation: producer,
            result_home: sample_home(99, 501, 78),
        };
        assert!(mismatched.structural_result_home().is_some());
        assert!(mismatched.structural_result().is_none());

        let case_source = TargetStructuralCaseSource::Home(sample_home(12, 500, 77));
        assert_eq!(case_source.place(), place);
        assert_eq!(case_source.structural_type(), structural_type);
    }

    #[test]
    fn classification_keeps_its_producer_and_requires_an_operation_result() {
        use semantic_vocabulary::{
            BlockId, BoundaryMachineId, IeeeFloatFormat, ScalarType, ValueId,
        };
        use terminal_psi::{StructuralAccess, StructuralParameterDeclaration};

        let producer = OperationId::new(20).unwrap();
        let classify = |result_home| {
            let operation = IeeeFloatArithmeticOperation::Classify;
            let format = IeeeFloatFormat::Binary32;
            TargetUnitOperation::IeeeFloatClassify {
                psi_operation: producer,
                boundary: BoundaryMachineId::new(1).unwrap(),
                execution: BoundaryExecutionBinding::CompilerBuiltin(
                    CompilerBuiltinExecution::NearestIeeeFloatArithmetic { operation, format },
                ),
                realization: NearestIeeeFloatArithmeticRealization {
                    operation,
                    format,
                    x86_scalar_fma: None,
                },
                result_home,
                argument: TargetUnitScalarArgumentSource::Parameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                    scalar_type: ScalarType::IeeeFloat(format),
                },
            }
        };
        let classification = classify(sample_home(99, 501, 78));
        let (operation, result) = classification.structural_result().unwrap();
        assert_eq!(operation, producer);
        assert_eq!(result.place, PlaceId::new(501).unwrap());

        let block_home = TargetStructuralHomeRequirement {
            origin: TargetStructuralHomeOrigin::BlockParameter {
                block: BlockId::new(1).unwrap(),
                declaration: StructuralParameterDeclaration {
                    place: result.place,
                    position: 0,
                    structural_type: result.structural_type,
                    multiplicity: result.multiplicity,
                    access: StructuralAccess::SharedBorrow,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                },
            },
            layout: TargetStructuralHomeLayout::Aggregate(ValueShape::integer(8, 8)),
        };
        let from_block = classify(block_home);
        assert!(from_block.structural_result_home().is_some());
        assert!(from_block.structural_result().is_none());
    }
}
