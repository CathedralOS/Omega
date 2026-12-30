// Control-flow, alternative-size, and relocation obligations extracted during encoding
// so layout can place blocks without inspecting source operands or virtual-register defs.

use selected_instructions::{
    MachineAlternative, SelectedBlockId, SelectedImageAddressReference, SelectedInstructionId,
};
use semantic_vocabulary::{BoundaryMachineId, EdgeId, MachineId};
use std::ops::Deref;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedLayoutRequirements {
    pub machine: post_allocation_machine::PostAllocationMachinePlanHandle,
    pub selected: selected_instructions::SelectedInstructionPlanHandle,
    pub target: target::NativeTarget,
    pub functions: Vec<EncodedLayoutFunction>,
    pub alternatives: Vec<EncodedFunctionAlternatives>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedLayoutFunction {
    pub machine: MachineId,
    pub entry_block: SelectedBlockId,
    pub blocks: Vec<EncodedLayoutBlock>,
}
impl EncodedLayoutFunction {
    pub fn block(&self, id: SelectedBlockId) -> Option<&EncodedLayoutBlock> {
        // Fast path when blocks are stored in dense 0-based `SelectedBlockId` order;
        // sparse canonical block tables are strictly sorted by `SelectedBlockId`.
        if let Some(block) = self.blocks.get(id.0 as usize)
            && block.id == id
        {
            return Some(block);
        }
        self.blocks
            .binary_search_by_key(&id, |block| block.id)
            .ok()
            .map(|index| &self.blocks[index])
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedLayoutBlock {
    pub id: SelectedBlockId,
    pub instructions: Vec<EncodedLayoutRow>,
    pub terminator: EncodedLayoutTerminator,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EncodedLayoutRow {
    pub id: SelectedInstructionId,
    pub kind: EncodedLayoutOperation,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EncodedLayoutOperation {
    Ordinary,
    CompareI64Zero,
    CopyI64,
    ConditionalBranchNonZero,
    ConditionalBranchZero,
    BranchIfNonZeroI64,
    BranchIfZeroI64,
    ConditionalBranchU64LessThan,
    ConditionalBranchI64LessThan,
    ConditionalBranchU64GreaterOrEqual,
    ConditionalBranchI64GreaterOrEqual,
    ConditionalBranchU64LessOrEqual,
    ConditionalBranchU64GreaterThan,
    Call {
        callee: Option<MachineId>,
    },
    NormalizedForeignCall {
        boundary: BoundaryMachineId,
        ordinal: u32,
    },
    ImageAddress {
        reference: SelectedImageAddressReference,
    },
}
impl EncodedLayoutOperation {
    pub fn machine_callee(self) -> Option<MachineId> {
        if let Self::Call { callee } = self {
            callee
        } else {
            None
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EncodedLayoutSuccessor {
    pub psi_edge: Option<EdgeId>,
    pub block: SelectedBlockId,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EncodedLayoutTerminator {
    Return {
        instruction: EncodedLayoutRow,
    },
    Stop {
        instruction: EncodedLayoutRow,
    },
    Jump {
        instruction: EncodedLayoutRow,
        successor: EncodedLayoutSuccessor,
    },
    ConditionalBranch {
        instruction: EncodedLayoutRow,
        when_nonzero: EncodedLayoutSuccessor,
        when_zero: EncodedLayoutSuccessor,
    },
    ConditionalBranchZero {
        instruction: EncodedLayoutRow,
        when_zero: EncodedLayoutSuccessor,
        when_nonzero: EncodedLayoutSuccessor,
    },
    ConditionalBranchU64LessThan {
        instruction: EncodedLayoutRow,
        when_less: EncodedLayoutSuccessor,
        when_not_less: EncodedLayoutSuccessor,
    },
    ConditionalBranchI64LessThan {
        instruction: EncodedLayoutRow,
        when_less: EncodedLayoutSuccessor,
        when_not_less: EncodedLayoutSuccessor,
    },
    ConditionalBranchU64GreaterOrEqual {
        instruction: EncodedLayoutRow,
        when_not_less: EncodedLayoutSuccessor,
        when_less: EncodedLayoutSuccessor,
    },
    ConditionalBranchI64GreaterOrEqual {
        instruction: EncodedLayoutRow,
        when_not_less: EncodedLayoutSuccessor,
        when_less: EncodedLayoutSuccessor,
    },
    ConditionalBranchU64LessOrEqual {
        instruction: EncodedLayoutRow,
        when_less_or_equal: EncodedLayoutSuccessor,
        when_greater: EncodedLayoutSuccessor,
    },
    ConditionalBranchU64GreaterThan {
        instruction: EncodedLayoutRow,
        when_greater: EncodedLayoutSuccessor,
        when_less_or_equal: EncodedLayoutSuccessor,
    },
}
impl EncodedLayoutTerminator {
    pub fn instruction(&self) -> &EncodedLayoutRow {
        match self {
            Self::Return { instruction }
            | Self::Stop { instruction }
            | Self::Jump { instruction, .. }
            | Self::ConditionalBranch { instruction, .. }
            | Self::ConditionalBranchZero { instruction, .. }
            | Self::ConditionalBranchU64LessThan { instruction, .. }
            | Self::ConditionalBranchI64LessThan { instruction, .. }
            | Self::ConditionalBranchU64GreaterOrEqual { instruction, .. }
            | Self::ConditionalBranchI64GreaterOrEqual { instruction, .. }
            | Self::ConditionalBranchU64LessOrEqual { instruction, .. }
            | Self::ConditionalBranchU64GreaterThan { instruction, .. } => instruction,
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedFunctionAlternatives {
    pub machine: MachineId,
    pub blocks: Vec<EncodedBlockAlternatives>,
}
impl EncodedFunctionAlternatives {
    pub fn instructions(&self) -> impl Iterator<Item = &EncodedAlternativeRequirement> {
        self.blocks.iter().flat_map(|block| &block.instructions)
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedBlockAlternatives {
    pub block: SelectedBlockId,
    pub instructions: Vec<EncodedAlternativeRequirement>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedAlternativeRequirement {
    pub instruction: SelectedInstructionId,
    pub alternative: EncodedAlternativeDeclaration,
}
#[derive(Debug, Clone, Eq)]
pub struct EncodedAlternativeDeclaration {
    alternative: Arc<MachineAlternative>,
}

impl EncodedAlternativeDeclaration {
    pub fn from_shared(alternative: Arc<MachineAlternative>) -> Self {
        Self { alternative }
    }
}

impl PartialEq for EncodedAlternativeDeclaration {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.alternative, &other.alternative)
            || (self.alternative.key == other.alternative.key
                && self.alternative.size == other.alternative.size
                && self.alternative.encoded == other.alternative.encoded)
    }
}

impl Deref for EncodedAlternativeDeclaration {
    type Target = MachineAlternative;

    fn deref(&self) -> &Self::Target {
        &self.alternative
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encoded_alternative_declaration_shares_storage_and_compares_fields() {
        use selected_instructions::{
            MachineAlternativeApplicability, MachineAlternativeFamily, MachineAlternativeKey,
            MachineEncodedEffects, MachineLatencyKnowledge, MachineSizeKnowledge,
        };
        let base = MachineAlternative {
            key: MachineAlternativeKey {
                family: MachineAlternativeFamily::PrefetchRead,
                variant: 0,
            },
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::ExactBytes(4),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new()),
        };
        let shared = Arc::new(base.clone());
        let first = EncodedAlternativeDeclaration::from_shared(Arc::clone(&shared));
        let second = EncodedAlternativeDeclaration::from_shared(Arc::new(base));
        assert_eq!(first, second);
        assert_eq!(first.key, second.key);
        assert_eq!(first.size, second.size);
        assert_eq!(first.encoded, second.encoded);
    }

    fn empty_block(id: u32) -> EncodedLayoutBlock {
        EncodedLayoutBlock {
            id: SelectedBlockId(id),
            instructions: Vec::new(),
            terminator: EncodedLayoutTerminator::Return {
                instruction: EncodedLayoutRow {
                    id: SelectedInstructionId(id),
                    kind: EncodedLayoutOperation::Ordinary,
                },
            },
        }
    }

    #[test]
    fn encoded_layout_function_block_lookup_handles_dense_sparse_and_missing() {
        let function = EncodedLayoutFunction {
            machine: MachineId::new(1).unwrap(),
            entry_block: SelectedBlockId(0),
            blocks: vec![empty_block(0), empty_block(1), empty_block(7)],
        };
        assert_eq!(
            function.block(SelectedBlockId(0)).unwrap().id,
            SelectedBlockId(0)
        );
        assert_eq!(
            function.block(SelectedBlockId(1)).unwrap().id,
            SelectedBlockId(1)
        );
        assert_eq!(
            function.block(SelectedBlockId(7)).unwrap().id,
            SelectedBlockId(7)
        );
        assert!(function.block(SelectedBlockId(99)).is_none());

        let sparse_sorted = EncodedLayoutFunction {
            machine: MachineId::new(1).unwrap(),
            entry_block: SelectedBlockId(2),
            blocks: vec![empty_block(2), empty_block(7)],
        };
        assert_eq!(
            sparse_sorted.block(SelectedBlockId(2)).unwrap().id,
            SelectedBlockId(2)
        );
        assert_eq!(
            sparse_sorted.block(SelectedBlockId(7)).unwrap().id,
            SelectedBlockId(7)
        );
        assert!(sparse_sorted.block(SelectedBlockId(0)).is_none());
        assert!(sparse_sorted.block(SelectedBlockId(1)).is_none());
    }
}
