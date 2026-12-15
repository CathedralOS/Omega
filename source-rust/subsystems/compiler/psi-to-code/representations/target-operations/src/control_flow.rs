/*
Target-lowered functions preserve explicit basic-block control graphs, block-parameter telescopes, and result-bearing exit terminators alongside their evaluated ABI calling plans. We define `TargetFunction`, `TargetControlGraph`, `TargetControlBlock`, and `TargetControlTerminator` in one module.

Keeping the function container and its control graph together makes clear how function-level ABI declarations (`scalar_abi`, `mixed_structural_scalar_abi`, `call_plan`) bind to entry block parameters and return/invocation terminators.
*/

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
    pub assembly_register_versions: Vec<operation_operands::values::AssemblyRegisterVersion>,
    pub assembly_hardware_entry: Option<terminal_psi::AssemblyHardwareEntry>,
    pub machine: MachineId,
    pub attachment: Option<StructuralTypeId>, // Terminal attachment retained for artifact-side nominal cleanup validation.
    pub scalar_abi: Option<ScalarFunctionAbi>,
    pub mixed_structural_scalar_abi: Option<MixedStructuralScalarFunctionAbi>,
    pub structural_contract: Option<TargetStructuralContract>,
    pub provenance: TerminalPsiProvenance,
    pub graph: TargetControlGraph,
}

/// Storage and custody declarations needed to select this function.
/// ABI placements remain in the graph; these declarations carry their semantic obligations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetStructuralContract {
    pub parameters: Vec<terminal_psi::StructuralParameterDeclaration>,
    pub places: Vec<terminal_psi::StructuralPlaceDeclaration>,
    pub entry_claims: Vec<terminal_psi::EntryClaim>,
    pub published_service_ceiling: Vec<semantic_vocabulary::ServiceId>,
    pub result: Option<terminal_psi::StructuralResultDeclaration>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetControlGraph {
    pub structural_types: structural_storage::structural_type_catalog::StructuralTypeCatalog,
    pub call_plan: CallPlan,
    pub scalar_parameters: Vec<ScalarAbiValue>,
    pub parameters: Vec<TargetStructuralParameter>,
    pub entry: BlockId,
    pub blocks: Vec<TargetControlBlock>,
}

impl TargetControlGraph {
    pub fn operations(&self) -> impl Iterator<Item = &TargetUnitOperation> + '_ {
        self.blocks.iter().flat_map(|block| block.operations())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetControlBlock {
    pub block: BlockId,
    pub parameters: Vec<TargetScalarBlockParameter>,
    pub structural_parameters: Vec<terminal_psi::StructuralParameterDeclaration>,
    pub operations: Vec<crate::TargetInstruction>, // Nonterminal operations only; control is owned by `terminator`.
    pub terminator: TargetControlTerminator,
    pub terminator_metadata: TargetOperationMetadata,
}

/// Execution charges and custody annotations retained by the target producer.
/// This is not an executable operation or a reference to an earlier body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetOperationMetadata {
    pub work: Vec<operation_evidence::provenance::WorkSettlement>,
    pub effect: operation_evidence::provenance::EffectLink,
    pub ownership: Vec<operation_evidence::provenance::OwnershipEvent>,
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
    pub indices: Vec<crate::TargetStructuralRuntimeIndex>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetControlTerminator {
    EliminateEmpty {
        psi_edge: EdgeId,
        source: semantic_vocabulary::PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
    },
    InvokeNoNormal {
        psi_edge: EdgeId,
        callee: MachineId,
        call_plan: calling_conventions::CallPlan,
        scalar_arguments: Vec<crate::TargetUnitScalarCallArgument>,
        arguments: Vec<crate::TargetStructuralArgument>,
        access_bindings: Vec<crate::TargetAccessCallBinding>,
        claim_transfers: Vec<terminal_psi::ClaimTransfer>,
        requirement_obligations: Vec<semantic_vocabulary::ObligationId>,
        crash_continuations: Vec<terminal_psi::CrashRouteBucket>,
        declared_result: operation_operands::values::AbstractFunctionResult,
    },
    ExternalCompletion {
        psi_edge: EdgeId,
        boundary: semantic_vocabulary::BoundaryMachineId,
        kind: semantic_vocabulary::ExternalCompletionKind,
        binding: crate::ExternalCompletionBinding,
        arguments: Vec<crate::TargetUnitScalarCallArgument>,
        structural_arguments: Vec<terminal_psi::StructuralArgument>,
        requirement_obligations: Vec<semantic_vocabulary::ObligationId>,
        frontier_lower_bound: Vec<semantic_vocabulary::ClaimId>,
    },
    Crash {
        psi_edge: EdgeId,
        cause: terminal_psi::CrashCause,
        site_guard: Vec<terminal_psi::CrashPredicateTerm>,
        frontier_lower_bound: Vec<semantic_vocabulary::ClaimId>,
    },
    PrivilegeExit {
        psi_edge: EdgeId,
        machine_control: semantic_vocabulary::ServiceId,
        interrupt_control: semantic_vocabulary::ServiceId,
        kind: terminal_psi::PrivilegeExitKind,
        operands: Vec<crate::TargetUnitScalarArgumentSource>,
        restored_registers: Option<TargetPrivilegeExitRegisters>,
    },
    ReturnStructural {
        psi_edge: EdgeId,
        source: TargetStructuralReturnSource,
        cleanup_actions: Vec<TerminalAffineCleanupAction>,
    },
    ReturnScalar {
        psi_edge: EdgeId,
        source_value: ValueId,
        expression: crate::TargetScalarExpression,
        cleanup_actions: Vec<TerminalAffineCleanupAction>,
    },
    StructuralCase {
        /// Original checked terminator, independent of this graph's current block.
        psi_block: BlockId,
        source: TargetStructuralCaseSource,
        path: Vec<terminal_psi::StructuralPathSegment>,
        indices: Vec<crate::TargetStructuralRuntimeIndex>,
        byte_offset: u32,
        layout: calling_conventions::ConventionalSumLayout,
        /// Pointer words crossed to reach the sum, in chase order.
        ///
        /// Stage 02 records this chase while projecting the sum. Selection
        /// borrows the list. `region_byte_size` is the region those words
        /// address: the sum's own size when the chase is empty and the sum
        /// fills its region, and the referent's size after a chase. A sum
        /// that is only a field of that referent is smaller than the region.
        pointer_slots: Vec<TargetCasePointerSlot>,
        region_byte_size: u32,
        cases: Vec<TargetControlCaseSuccessor>,
    },
    Return {
        psi_edge: EdgeId,
        cleanup_actions: Vec<TerminalAffineCleanupAction>,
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
    pub payloads: Vec<TargetControlCasePayload>,
    pub structural_bindings: Vec<operation_operands::values::AbstractStructuralBinding>,
    pub structural_indices: Vec<Vec<crate::TargetStructuralRuntimeIndex>>,
    pub work: Vec<operation_evidence::provenance::WorkSettlement>,
    pub cleanup_actions: Vec<terminal_psi::TerminalAffineCleanupAction>,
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
    pub bindings: Vec<ValueBinding>,
    pub structural_bindings: Vec<operation_operands::values::AbstractStructuralBinding>,
    pub structural_indices: Vec<Vec<crate::TargetStructuralRuntimeIndex>>,
    pub work: Vec<operation_evidence::provenance::WorkSettlement>,
    pub cleanup_actions: Vec<TerminalAffineCleanupAction>,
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
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        };
        let block = TargetControlBlock {
            block: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: vec![parameter(10, 0), parameter(20, 1), parameter(10, 2)],
            operations: Vec::new(),
            terminator: TargetControlTerminator::Return {
                psi_edge: edge,
                cleanup_actions: Vec::new(),
            },
            terminator_metadata: TargetOperationMetadata {
                work: Vec::new(),
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: Vec::new(),
            },
        };
        let binding = |parameter, source| AbstractStructuralBinding {
            parameter: place(parameter),
            argument: StructuralArgument {
                place: place(source),
                path: Vec::new(),
                access: StructuralAccess::SharedBorrow,
            },
        };
        let successor = TargetControlSuccessor {
            psi_edge: edge,
            target: block.block,
            bindings: Vec::new(),
            structural_bindings: vec![binding(10, 100), binding(20, 200), binding(10, 300)],
            structural_indices: Vec::new(),
            work: Vec::new(),
            cleanup_actions: Vec::new(),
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
