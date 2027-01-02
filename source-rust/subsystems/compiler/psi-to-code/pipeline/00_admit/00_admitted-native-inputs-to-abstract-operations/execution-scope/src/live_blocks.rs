//! Target-aware static CFG reachability over a single checked `TerminalMachine`.
//!
//! Prunes `Terminator::Conditional` arms controlled by `BooleanConstant`,
//! `BooleanNot` of a statically known boolean, or foreign-ISA `CpuSupports`
//! queries (which are statically `false` on any other architecture). This
//! ensures dead target-specific assembly arms do not pull incompatible
//! machines into `NativeExecutionScope` or emit unreachable calls in Stage 00.

use semantic_vocabulary::{BlockId, ValueId};
use std::collections::HashMap;
use target::CpuFeature;
use terminal_psi::{OperationKind, RegisterTargetApplicability, TerminalMachine, Terminator};

/// Target-specific reachability and folded-conditional decisions for one machine.
#[derive(Debug, Clone)]
pub struct LiveBlocks {
    pub reachable: Vec<bool>,
    pub folded_conditionals: Vec<Option<bool>>,
}

impl LiveBlocks {
    /// Compute statically reachable blocks starting from `body.entry`.
    /// Verbatim assembly machines retain every block untouched.
    pub fn compute(target_name: &str, body: &TerminalMachine) -> Self {
        let count = body.blocks.len();
        if count == 0 || body.assembly_verbatim {
            return Self {
                reachable: vec![true; count],
                folded_conditionals: vec![None; count],
            };
        }
        let Some(entry_index) = body.blocks.iter().position(|block| block.id == body.entry) else {
            return Self {
                reachable: vec![true; count],
                folded_conditionals: vec![None; count],
            };
        };

        let block_index = |id: BlockId| body.blocks.iter().position(|block| block.id == id);

        let mut reachable = vec![false; count];
        let mut folded_conditionals = vec![None; count];
        let mut known_bools: HashMap<ValueId, bool> = HashMap::new();
        reachable[entry_index] = true;

        // Iterate to fixed point so SSA definitions in dominating blocks are
        // visible regardless of block vector ordering.
        loop {
            let mut changed = false;
            for index in 0..count {
                if !reachable[index] {
                    continue;
                }
                let block = &body.blocks[index];
                for operation in &block.operations {
                    let Some(result) = operation.result.scalar() else {
                        continue;
                    };
                    let evaluated = if let OperationKind::BooleanConstant { value } =
                        &operation.kind
                    {
                        Some(*value)
                    } else if let OperationKind::BooleanNot { operand } = &operation.kind {
                        known_bools.get(operand).map(|value| !value)
                    } else if let OperationKind::BooleanEqual { left, right } = &operation.kind {
                        match (known_bools.get(left), known_bools.get(right)) {
                            (Some(left), Some(right)) => Some(left == right),
                            _ => None,
                        }
                    } else if let OperationKind::CpuSupports { feature } = &operation.kind {
                        foreign_isa_feature_is_false(target_name, *feature).then_some(false)
                    } else {
                        None
                    };
                    if let Some(value) = evaluated
                        && known_bools.insert(result.id, value) != Some(value)
                    {
                        changed = true;
                    }
                }
                match &block.terminator {
                    Terminator::Jump { target, .. } => {
                        if let Some(target_idx) = block_index(*target)
                            && !reachable[target_idx]
                        {
                            reachable[target_idx] = true;
                            changed = true;
                        }
                    }
                    Terminator::Conditional {
                        condition,
                        when_true,
                        when_false,
                    } => {
                        let decision = known_bools.get(condition).copied();
                        if folded_conditionals[index] != decision {
                            folded_conditionals[index] = decision;
                            changed = true;
                        }
                        let targets: [Option<BlockId>; 2] = match decision {
                            Some(true) => [Some(when_true.target), None],
                            Some(false) => [Some(when_false.target), None],
                            None => [Some(when_true.target), Some(when_false.target)],
                        };
                        for target in targets.into_iter().flatten() {
                            if let Some(target_idx) = block_index(target)
                                && !reachable[target_idx]
                            {
                                reachable[target_idx] = true;
                                changed = true;
                            }
                        }
                    }
                    Terminator::StructuralCase { cases, .. } => {
                        for successor in cases {
                            if let Some(target_idx) = block_index(successor.target)
                                && !reachable[target_idx]
                            {
                                reachable[target_idx] = true;
                                changed = true;
                            }
                        }
                    }
                    Terminator::EliminateEmpty { .. }
                    | Terminator::InvokeNoNormal { .. }
                    | Terminator::ExternalCompletion { .. }
                    | Terminator::Return { .. }
                    | Terminator::ReturnUnit { .. }
                    | Terminator::ReturnStructural { .. }
                    | Terminator::Crash { .. }
                    | Terminator::PrivilegeExit { .. } => {}
                }
            }
            if !changed {
                break;
            }
        }

        // If no conditional was folded, retain every block (matching legacy
        // scan behavior for synthetic fixtures with disconnected blocks).
        if folded_conditionals.iter().all(Option::is_none) {
            return Self {
                reachable: vec![true; count],
                folded_conditionals,
            };
        }

        Self {
            reachable,
            folded_conditionals,
        }
    }
}

fn foreign_isa_feature_is_false(target_name: &str, feature: CpuFeature) -> bool {
    match feature {
        CpuFeature::X86_64(_) => {
            !RegisterTargetApplicability::X86_64.accepts_target_name(target_name)
        }
        CpuFeature::Aarch64(_) => {
            !RegisterTargetApplicability::Aarch64.accepts_target_name(target_name)
        }
    }
}
