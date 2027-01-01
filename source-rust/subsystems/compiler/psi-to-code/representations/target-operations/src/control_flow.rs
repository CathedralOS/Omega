// Function containers, basic-block control graphs, block-parameter telescopes, and exit
// terminators for target-lowered functions.

use crate::TargetCasePointerSlot;
use crate::{
    MixedStructuralScalarFunctionAbi, ScalarAbiValue, ScalarFunctionAbi, TargetBooleanExpression,
    TargetStructuralParameter, TargetUnitOperation, TerminalPsiProvenance,
};
use calling_conventions::CallPlan;
use operation_operands::values::ValueBinding;
use semantic_vocabulary::{BlockId, EdgeId, MachineId, ScalarType, StructuralTypeId, ValueId};
use terminal_psi::TerminalAffineCleanupAction;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetFunction {
    pub assembly_return: Option<terminal_psi::AsmRegisterView>,
    pub assembly_register_versions:
        std::sync::Arc<[operation_operands::values::AssemblyRegisterVersion]>,
    pub assembly_hardware_entry: Option<terminal_psi::AssemblyHardwareEntry>,
    pub assembly_verbatim: bool,
    pub machine: MachineId,
    pub attachment: Option<StructuralTypeId>, // Terminal attachment retained for artifact-side nominal cleanup validation.
    pub scalar_abi: Option<ScalarFunctionAbi>,
    pub mixed_structural_scalar_abi: Option<MixedStructuralScalarFunctionAbi>,
    pub structural_contract: Option<TargetStructuralContract>,
    pub provenance: TerminalPsiProvenance,
    pub graph: TargetControlGraph,
    /// Sorted, deduplicated `ValueId`s whose Terminal Psi declaration carries `ScalarSecrecy::Secret`.
    pub secret_values: std::sync::Arc<[ValueId]>,
}

/// Storage and custody declarations needed to select this function.
/// ABI placements remain in the graph; these declarations carry their semantic obligations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetStructuralContract {
    pub parameters: std::sync::Arc<[terminal_psi::StructuralParameterDeclaration]>,
    pub places: std::sync::Arc<[terminal_psi::StructuralPlaceDeclaration]>,
    pub entry_claims: std::sync::Arc<[terminal_psi::EntryClaim]>,
    pub block_entry_claims: std::sync::Arc<[terminal_psi::EntryClaim]>,
    pub published_service_ceiling: std::sync::Arc<[semantic_vocabulary::ServiceId]>,
    pub result: Option<terminal_psi::StructuralResultDeclaration>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetControlGraph {
    pub structural_types: structural_storage::structural_type_catalog::StructuralTypeCatalog,
    pub call_plan: CallPlan,
    pub scalar_parameters: std::sync::Arc<[ScalarAbiValue]>, // Entry ABI scalars bound before block-local values.
    pub parameters: std::sync::Arc<[TargetStructuralParameter]>, // Entry structural parameters matching `call_plan` placements.
    pub entry: BlockId, // Must match one block in `blocks`.
    /// A worker publishes this whole graph once. Explicit auditors retain the plan.
    pub blocks: Box<[TargetControlBlock]>,
}

impl TargetControlGraph {
    pub fn operations(&self) -> impl Iterator<Item = &TargetUnitOperation> + '_ {
        self.blocks.iter().flat_map(|block| block.operations())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetControlBlock {
    pub block: BlockId,
    pub parameters: std::sync::Arc<[TargetScalarBlockParameter]>,
    pub structural_parameters: std::sync::Arc<[terminal_psi::StructuralParameterDeclaration]>,
    pub operations: Box<[crate::TargetInstruction]>, // Nonterminal operations only; control is owned by `terminator`.
    pub terminator: TargetControlTerminator,
    pub terminator_metadata: TargetOperationMetadata,
}

/// Execution charges and custody annotations retained by the target producer.
/// This is not an executable operation or a reference to an earlier body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetOperationMetadata {
    pub work: std::sync::Arc<[operation_evidence::provenance::WorkSettlement]>,
    pub effect: operation_evidence::provenance::EffectLink,
    pub ownership: std::sync::Arc<[operation_evidence::provenance::OwnershipEvent]>,
}

impl TargetControlBlock {
    /// Borrow kinds for semantic queries while full instruction records stay block-owned.
    pub fn operations(&self) -> impl ExactSizeIterator<Item = &TargetUnitOperation> + Clone {
        self.operations.iter().map(|instruction| &instruction.kind)
    }

    pub fn structural_parameter(
        &self,
        place: semantic_vocabulary::PlaceId,
    ) -> Option<&terminal_psi::StructuralParameterDeclaration> {
        terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.structural_parameters,
            place,
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetScalarBlockParameter {
    pub value: ValueId,
    pub scalar_type: ScalarType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetPrivilegeExitRegisters {
    pub source: terminal_psi::StructuralArgument,
    pub indices: std::sync::Arc<[crate::TargetStructuralRuntimeIndex]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetControlTerminator {
    EliminateEmpty {
        psi_edge: EdgeId,
        source: semantic_vocabulary::PlaceId,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
    },
    InvokeNoNormal {
        psi_edge: EdgeId,
        callee: MachineId,
        call_plan: calling_conventions::CallPlan,
        scalar_arguments: std::sync::Arc<[crate::TargetUnitScalarCallArgument]>,
        arguments: std::sync::Arc<[crate::TargetStructuralArgument]>,
        access_bindings: std::sync::Arc<[crate::TargetAccessCallBinding]>,
        claim_transfers: std::sync::Arc<[terminal_psi::ClaimTransfer]>,
        requirement_obligations: std::sync::Arc<[semantic_vocabulary::ObligationId]>,
        crash_continuations: std::sync::Arc<[terminal_psi::CrashRouteBucket]>,
        declared_result: operation_operands::values::AbstractFunctionResult,
    },
    ExternalCompletion {
        psi_edge: EdgeId,
        boundary: semantic_vocabulary::BoundaryMachineId,
        kind: semantic_vocabulary::ExternalCompletionKind,
        binding: crate::ExternalCompletionBinding,
        arguments: std::sync::Arc<[crate::TargetUnitScalarCallArgument]>,
        structural_arguments: std::sync::Arc<[terminal_psi::StructuralArgument]>,
        requirement_obligations: std::sync::Arc<[semantic_vocabulary::ObligationId]>,
        frontier_lower_bound: std::sync::Arc<[semantic_vocabulary::ClaimId]>,
    },
    Crash {
        psi_edge: EdgeId,
        cause: terminal_psi::CrashCause,
        site_guard: std::sync::Arc<[terminal_psi::CrashPredicateTerm]>,
        frontier_lower_bound: std::sync::Arc<[semantic_vocabulary::ClaimId]>,
    },
    PrivilegeExit {
        psi_edge: EdgeId,
        machine_control: semantic_vocabulary::ServiceId,
        interrupt_control: semantic_vocabulary::ServiceId,
        kind: terminal_psi::PrivilegeExitKind,
        operands: std::sync::Arc<[crate::TargetUnitScalarArgumentSource]>,
        restored_registers: Option<TargetPrivilegeExitRegisters>,
    },
    ReturnStructural {
        psi_edge: EdgeId,
        source: TargetStructuralReturnSource,
        cleanup_actions: std::sync::Arc<[TerminalAffineCleanupAction]>,
    },
    ReturnScalar {
        psi_edge: EdgeId,
        source_value: ValueId,
        expression: crate::TargetScalarExpression,
        cleanup_actions: std::sync::Arc<[TerminalAffineCleanupAction]>,
    },
    StructuralCase {
        /// Original checked terminator, independent of this graph's current block.
        psi_block: BlockId,
        source: TargetStructuralCaseSource,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        indices: std::sync::Arc<[crate::TargetStructuralRuntimeIndex]>,
        byte_offset: u32,
        layout: std::sync::Arc<calling_conventions::ConventionalSumLayout>,
        /// Pointer words crossed to reach the sum, in chase order.
        ///
        /// Stage 02 records this chase while projecting the sum. Selection
        /// borrows the list. `region_byte_size` is the region those words
        /// address: the sum's own size when the chase is empty and the sum
        /// fills its region, and the referent's size after a chase. A sum
        /// that is only a field of that referent is smaller than the region.
        pointer_slots: std::sync::Arc<[TargetCasePointerSlot]>,
        region_byte_size: u32,
        cases: std::sync::Arc<[TargetControlCaseSuccessor]>,
    },
    Return {
        psi_edge: EdgeId,
        cleanup_actions: std::sync::Arc<[TerminalAffineCleanupAction]>,
    },
    Jump {
        successor: TargetControlSuccessor,
    },
    Conditional {
        condition_source: ValueId,
        condition: TargetBooleanExpression,
        when_true: TargetControlSuccessor,
        when_false: TargetControlSuccessor,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetStructuralReturnSource {
    SharedDescriptor { place: semantic_vocabulary::PlaceId },
    Home(crate::TargetStructuralHomeRequirement),
    Parameter(TargetStructuralParameter),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetStructuralCaseSource {
    Home(crate::TargetStructuralHomeRequirement),
    Parameter {
        parameter: TargetStructuralParameter,
        layout: crate::TargetStructuralHomeLayout,
    },
    BorrowedParameter {
        parameter: TargetStructuralParameter,
        layout: crate::TargetStructuralHomeLayout,
    },
    BorrowedBlockParameter {
        parameter: terminal_psi::StructuralParameterDeclaration,
        layout: crate::TargetStructuralHomeLayout,
    },
}

impl TargetStructuralCaseSource {
    pub const fn place(&self) -> semantic_vocabulary::PlaceId {
        match self {
            Self::Home(home) => home.place(),
            Self::Parameter { parameter, .. } | Self::BorrowedParameter { parameter, .. } => {
                parameter.place
            }
            Self::BorrowedBlockParameter { parameter, .. } => parameter.place,
        }
    }

    pub const fn structural_type(&self) -> semantic_vocabulary::StructuralTypeId {
        match self {
            Self::Home(home) => home.structural_type(),
            Self::Parameter { parameter, .. } | Self::BorrowedParameter { parameter, .. } => {
                parameter.structural_type
            }
            Self::BorrowedBlockParameter { parameter, .. } => parameter.structural_type,
        }
    }

    pub const fn layout(&self) -> &crate::TargetStructuralHomeLayout {
        match self {
            Self::Home(home) => &home.layout,
            Self::Parameter { layout, .. }
            | Self::BorrowedParameter { layout, .. }
            | Self::BorrowedBlockParameter { layout, .. } => layout,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetControlCaseSuccessor {
    pub psi_edge: EdgeId,
    pub case: semantic_vocabulary::StructuralCaseId,
    pub case_tag: u64,
    pub target: BlockId,
    pub payloads: std::sync::Arc<[TargetControlCasePayload]>,
    pub structural_bindings:
        std::sync::Arc<[operation_operands::values::AbstractStructuralBinding]>,
    pub structural_indices: std::sync::Arc<[std::sync::Arc<[crate::TargetStructuralRuntimeIndex]>]>,
    pub work: std::sync::Arc<[operation_evidence::provenance::WorkSettlement]>,
    pub cleanup_actions: std::sync::Arc<[terminal_psi::TerminalAffineCleanupAction]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetControlCasePayload {
    pub field: semantic_vocabulary::StructuralFieldId,
    pub field_byte_offset: u32,
    pub parameter: crate::TargetScalarBlockValue,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetControlSuccessor {
    pub psi_edge: EdgeId,
    pub target: BlockId,
    pub bindings: std::sync::Arc<[ValueBinding]>,
    pub structural_bindings:
        std::sync::Arc<[operation_operands::values::AbstractStructuralBinding]>,
    pub structural_indices: std::sync::Arc<[std::sync::Arc<[crate::TargetStructuralRuntimeIndex]>]>,
    pub work: std::sync::Arc<[operation_evidence::provenance::WorkSettlement]>,
    pub cleanup_actions: std::sync::Arc<[TerminalAffineCleanupAction]>,
}

impl TargetControlSuccessor {
    pub fn structural_binding(
        &self,
        parameter: semantic_vocabulary::PlaceId,
    ) -> Option<&operation_operands::values::AbstractStructuralBinding> {
        self.structural_bindings
            .iter()
            .find(|binding| binding.parameter == parameter)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use operation_evidence::provenance::EffectLink;
    use operation_operands::values::AbstractStructuralBinding;
    use semantic_vocabulary::PlaceId;
    use terminal_psi::{
        StructuralAccess, StructuralArgument, StructuralMultiplicity,
        StructuralParameterDeclaration,
    };

    #[test]
    fn structural_lookups_borrow_the_first_matching_row_from_the_owner() {
        assert!(MachineId::new(0).is_none());
        assert!(PlaceId::new(0).is_none());
        let place = |number| PlaceId::new(number).unwrap();
        let edge = EdgeId::new(1).unwrap();
        let parameter = |number, position| StructuralParameterDeclaration {
            place: place(number),
            position,
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };
        let block = TargetControlBlock {
            block: BlockId::new(1).unwrap(),
            parameters: std::sync::Arc::from([]),
            structural_parameters: std::sync::Arc::from([
                parameter(10, 0),
                parameter(20, 1),
                parameter(10, 2),
            ]),
            operations: Box::new([]),
            terminator: TargetControlTerminator::Return {
                psi_edge: edge,
                cleanup_actions: std::sync::Arc::from([]),
            },
            terminator_metadata: TargetOperationMetadata {
                work: std::sync::Arc::from([]),
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: std::sync::Arc::from([]),
            },
        };
        let binding = |parameter, source| AbstractStructuralBinding {
            parameter: place(parameter),
            argument: StructuralArgument {
                place: place(source),
                path: Vec::new().into(),
                access: StructuralAccess::SharedBorrow,
            },
        };
        let successor = TargetControlSuccessor {
            psi_edge: edge,
            target: block.block,
            bindings: std::sync::Arc::from([]),
            structural_bindings: std::sync::Arc::from([
                binding(10, 100),
                binding(20, 200),
                binding(10, 300),
            ]),
            structural_indices: std::sync::Arc::from([]),
            work: std::sync::Arc::from([]),
            cleanup_actions: std::sync::Arc::from([]),
        };
        for (number, index) in [(10, 0), (20, 1)] {
            assert_eq!(
                block.structural_parameter(place(number)),
                Some(&block.structural_parameters[index])
            );
            assert_eq!(
                successor.structural_binding(place(number)),
                Some(&successor.structural_bindings[index])
            );
        }
        assert!(block.structural_parameter(place(30)).is_none());
        assert!(successor.structural_binding(place(30)).is_none());
    }
}
