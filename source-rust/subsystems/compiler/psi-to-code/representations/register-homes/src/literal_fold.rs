// Support module defining selected literal-fold policy bitmasks and rewrite plans.

use crate::AllocatorAvailabilityIdentity;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget, OptimizationWorkUsage};
use register_model::{RegisterConstraintKey, TargetRegisterEnvironmentIdentity};
use selected_instructions::{
    MachineEffectCatalogIdentity, SelectedBlockId, SelectedInstructionId, SelectedInstructionPlan,
    VirtualRegisterId,
};
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LiteralFoldPolicy {
    enabled_rules: u32,
}

impl LiteralFoldPolicy {
    const EXACT_ADD_BIT: u32 = 1 << 0;
    const EXACT_SUBTRACT_BIT: u32 = 1 << 1;
    const COMPARE_BIT: u32 = 1 << 2;
    const EXTENSION_BIT: u32 = 1 << 3;
    const LOAD8_INDEXED_BIT: u32 = 1 << 4;
    const COPY_BIT: u32 = 1 << 5;
    const BYTE_VIEW_ADDRESS_BIT: u32 = 1 << 6;
    const EXACT_DIVIDE_BIT: u32 = 1 << 7;
    const WRAPPING_REMAINDER_BIT: u32 = 1 << 8;
    const BITWISE_AND_ZERO_BIT: u32 = 1 << 9;
    const BITWISE_XOR_ZERO_BIT: u32 = 1 << 10;
    const WRAPPING_ADD_ZERO_BIT: u32 = 1 << 11;
    const BITWISE_AND_ONES_BIT: u32 = 1 << 12;
    const WRAPPING_REMAINDER_ZERO_BIT: u32 = 1 << 13;
    const EXACT_DIVIDE_ZERO_BIT: u32 = 1 << 14;
    const SATURATING_ADD_ZERO_BIT: u32 = 1 << 15;
    const SATURATING_SUBTRACT_ZERO_BIT: u32 = 1 << 16;
    const SATURATING_DIVIDE_ONE_BIT: u32 = 1 << 17;
    const SATURATING_DIVIDE_ZERO_BIT: u32 = 1 << 18;
    const SATURATING_SUBTRACT_ZERO_MINUEND_BIT: u32 = 1 << 19;
    const SATURATING_ADD_UPPER_BOUND_BIT: u32 = 1 << 20;
    const WRAPPING_REMAINDER_MINUS_ONE_BIT: u32 = 1 << 21;
    const SATURATING_SUBTRACT_UPPER_BOUND_BIT: u32 = 1 << 22;
    #[cfg(test)]
    const KNOWN_BITS: u32 = Self::EXACT_ADD_BIT
        | Self::EXACT_SUBTRACT_BIT
        | Self::COMPARE_BIT
        | Self::EXTENSION_BIT
        | Self::LOAD8_INDEXED_BIT
        | Self::COPY_BIT
        | Self::BYTE_VIEW_ADDRESS_BIT
        | Self::EXACT_DIVIDE_BIT
        | Self::WRAPPING_REMAINDER_BIT
        | Self::BITWISE_AND_ZERO_BIT
        | Self::BITWISE_XOR_ZERO_BIT
        | Self::WRAPPING_ADD_ZERO_BIT
        | Self::BITWISE_AND_ONES_BIT
        | Self::WRAPPING_REMAINDER_ZERO_BIT
        | Self::EXACT_DIVIDE_ZERO_BIT
        | Self::SATURATING_ADD_ZERO_BIT
        | Self::SATURATING_SUBTRACT_ZERO_BIT
        | Self::SATURATING_DIVIDE_ONE_BIT
        | Self::SATURATING_DIVIDE_ZERO_BIT
        | Self::SATURATING_SUBTRACT_ZERO_MINUEND_BIT
        | Self::SATURATING_ADD_UPPER_BOUND_BIT
        | Self::WRAPPING_REMAINDER_MINUS_ONE_BIT
        | Self::SATURATING_SUBTRACT_UPPER_BOUND_BIT;

    pub const EXACT_ADD: Self = Self {
        enabled_rules: Self::EXACT_ADD_BIT,
    };
    pub const EXACT_SUBTRACT: Self = Self {
        enabled_rules: Self::EXACT_SUBTRACT_BIT,
    };
    pub const COMPARE: Self = Self {
        enabled_rules: Self::COMPARE_BIT,
    };
    pub const EXTENSION: Self = Self {
        enabled_rules: Self::EXTENSION_BIT,
    };
    pub const LOAD8_INDEXED: Self = Self {
        enabled_rules: Self::LOAD8_INDEXED_BIT,
    };
    pub const COPY: Self = Self {
        enabled_rules: Self::COPY_BIT,
    };
    pub const BYTE_VIEW_ADDRESS: Self = Self {
        enabled_rules: Self::BYTE_VIEW_ADDRESS_BIT,
    };
    pub const EXACT_DIVIDE: Self = Self {
        enabled_rules: Self::EXACT_DIVIDE_BIT,
    };
    pub const WRAPPING_REMAINDER: Self = Self {
        enabled_rules: Self::WRAPPING_REMAINDER_BIT,
    };
    pub const BITWISE_AND_ZERO: Self = Self {
        enabled_rules: Self::BITWISE_AND_ZERO_BIT,
    };
    pub const BITWISE_XOR_ZERO: Self = Self {
        enabled_rules: Self::BITWISE_XOR_ZERO_BIT,
    };
    pub const WRAPPING_ADD_ZERO: Self = Self {
        enabled_rules: Self::WRAPPING_ADD_ZERO_BIT,
    };
    pub const BITWISE_AND_ONES: Self = Self {
        enabled_rules: Self::BITWISE_AND_ONES_BIT,
    };
    pub const WRAPPING_REMAINDER_ZERO: Self = Self {
        enabled_rules: Self::WRAPPING_REMAINDER_ZERO_BIT,
    };
    pub const EXACT_DIVIDE_ZERO: Self = Self {
        enabled_rules: Self::EXACT_DIVIDE_ZERO_BIT,
    };
    pub const SATURATING_ADD_ZERO: Self = Self {
        enabled_rules: Self::SATURATING_ADD_ZERO_BIT,
    };
    pub const SATURATING_SUBTRACT_ZERO: Self = Self {
        enabled_rules: Self::SATURATING_SUBTRACT_ZERO_BIT,
    };
    pub const SATURATING_DIVIDE_ONE: Self = Self {
        enabled_rules: Self::SATURATING_DIVIDE_ONE_BIT,
    };
    pub const SATURATING_DIVIDE_ZERO: Self = Self {
        enabled_rules: Self::SATURATING_DIVIDE_ZERO_BIT,
    };
    pub const SATURATING_SUBTRACT_ZERO_MINUEND: Self = Self {
        enabled_rules: Self::SATURATING_SUBTRACT_ZERO_MINUEND_BIT,
    };
    pub const SATURATING_ADD_UPPER_BOUND: Self = Self {
        enabled_rules: Self::SATURATING_ADD_UPPER_BOUND_BIT,
    };
    pub const WRAPPING_REMAINDER_MINUS_ONE: Self = Self {
        enabled_rules: Self::WRAPPING_REMAINDER_MINUS_ONE_BIT,
    };
    pub const SATURATING_SUBTRACT_UPPER_BOUND: Self = Self {
        enabled_rules: Self::SATURATING_SUBTRACT_UPPER_BOUND_BIT,
    };

    pub const fn empty() -> Self {
        Self { enabled_rules: 0 }
    }

    pub const fn contains(self, other: Self) -> bool {
        // An empty mask never counts as a contained rule set so callers cannot pass `empty()` as a wildcard.
        other.enabled_rules != 0 && self.enabled_rules & other.enabled_rules == other.enabled_rules
    }

    pub const fn union(self, other: Self) -> Self {
        Self {
            enabled_rules: self.enabled_rules | other.enabled_rules,
        }
    }

    pub const fn canonical_bits(self) -> u32 {
        self.enabled_rules
    }

    #[cfg(test)]
    pub const fn from_canonical_bits(bits: u32) -> Option<Self> {
        if bits == 0 || bits & !Self::KNOWN_BITS != 0 {
            None
        } else {
            Some(Self {
                enabled_rules: bits,
            })
        }
    }
}

#[derive(Debug, Clone, Eq)]
pub struct LiteralFoldPlan {
    pub source_selected: Arc<SelectedInstructionPlan>,
    pub register_environment: TargetRegisterEnvironmentIdentity,
    pub allocator_availability: AllocatorAvailabilityIdentity,
    pub machine_effect_catalog: MachineEffectCatalogIdentity,
    pub optimization_unit: OptimizationUnitIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub policy: LiteralFoldPolicy,
    pub budget: OptimizationWorkBudget,
    pub usage: OptimizationWorkUsage,
    pub functions: Vec<FunctionLiteralFold>,
    pub transformed_selected: Arc<SelectedInstructionPlan>,
}

impl PartialEq for LiteralFoldPlan {
    fn eq(&self, other: &Self) -> bool {
        self.policy == other.policy
            && self.work_schedule == other.work_schedule
            && self.budget == other.budget
            && self.usage == other.usage
            && self.register_environment == other.register_environment
            && self.allocator_availability == other.allocator_availability
            && self.machine_effect_catalog == other.machine_effect_catalog
            && self.optimization_unit == other.optimization_unit
            && self.functions.len() == other.functions.len()
            && self.functions == other.functions
            && (Arc::ptr_eq(&self.source_selected, &other.source_selected)
                || *self.source_selected == *other.source_selected)
            && (Arc::ptr_eq(&self.transformed_selected, &other.transformed_selected)
                || *self.transformed_selected == *other.transformed_selected)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionLiteralFold {
    pub machine: MachineId,
    pub actions: Vec<LiteralFoldAction>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LiteralFoldAction {
    pub block: SelectedBlockId,
    pub literal_instruction: SelectedInstructionId,
    pub victim: VirtualRegisterId,
    pub consumer_instruction: SelectedInstructionId,
    pub surviving: VirtualRegisterId,
    pub result: Option<VirtualRegisterId>,
    pub immediate: u64,
    pub immediate_constraint: RegisterConstraintKey,
}
