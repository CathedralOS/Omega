// Shared instruction-construction, block-edge, operand-probe, and work-budget primitives for
// selected-instruction optimizations and register-pressure recovery rewrites. Every pass in
// this layer builds on the same checked step counters (`rewrite_scan`, `cone_propagation`,
// `constant_fold_steps`), pure-copy shape checks (`integer_copy_row`, `carrier_pair`),
// single-use probes (`register_occurs_once`), boundary-settlement index shifts, and the
// `receipt!`/`sealed!` plan-sealing macros.
//
// `PreAllocationPolicy` packs the ten pre-allocation rewrite toggles into a single `u32`
// bitmask so callers can compose policies with `union`/`contains` and hash or serialize
// `canonical_bits()` directly.
//
// Scope boundary: this module provides target-independent building blocks only
// (`RegisterAllocationRuleTargetApplicability::TargetIndependent`). Pass execution, fixpoint
// loops, and target-specific legality checks live in the calling optimization and recovery
// crates.

pub mod block_edges;
pub mod operand_probes;
pub mod selected_operands;

use crate::rewriting::block_edges::function_at;
use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionPlan, SelectedOperand, VirtualRegisterId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegisterAllocationRuleTargetApplicability {
    TargetIndependent,
}

pub fn rewrite_scan(plan: &SelectedInstructionPlan, function: &SelectedFunction) -> Option<usize> {
    function_scan(function)?.checked_add(plan.functions.len())
}

pub fn required_function_rewrite_budget(
    function_count: usize,
    function: &SelectedFunction,
    budget: OptimizationWorkBudget,
) -> Option<OptimizationWorkBudget> {
    let operands = function.blocks.total_operand_count()?;
    let extent = function_scan(function)?
        .checked_add(function_count)?
        .checked_add(operands)?
        .checked_add(function.memory_accesses.len())?
        .checked_add(function_transports(function)?)?;
    Some(budget.for_extent(u64::try_from(extent).ok()?))
}

pub fn required_rewrite_budget(
    plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
    budget: OptimizationWorkBudget,
) -> Option<OptimizationWorkBudget> {
    required_function_rewrite_budget(plan.functions.len(), function, budget)
}

pub fn function_transports(function: &SelectedFunction) -> Option<usize> {
    function.blocks.total_transport_count()
}

pub fn function_scan(function: &SelectedFunction) -> Option<usize> {
    function.blocks.iter().try_fold(0usize, |total, block| {
        total.checked_add(block.instructions.len())?.checked_add(1)
    })
}

pub fn charge_steps<E>(
    steps: usize,
    budget: OptimizationWorkBudget,
    overflow: impl FnOnce() -> E,
    exceeded: impl FnOnce() -> E,
) -> Result<(), E> {
    if u64::try_from(steps).map_err(|_| overflow())? > budget.validation_steps() {
        return Err(exceeded());
    }
    Ok(())
}

// We require a pure two-operand `Use -> Def` integer copy row with no implicit registers,
// clobbers, fixed views, tied operands, or early clobbers; otherwise a rewrite inserting or
// folding a copy could introduce hidden register pressure or side effects.
pub fn integer_copy_row<E>(
    environment: &ValidatedTargetRegisterEnvironment,
    value_class: RegisterClassId,
    output_class: RegisterClassId,
    mismatch: impl Fn() -> E,
) -> Result<&RegisterInstructionConstraint, E> {
    let Some(row) = environment.constraint(environment.selected_keys().copy_i64) else {
        return Err(mismatch());
    };
    if !declares_pair(row, RegisterOperandAccess::Use, RegisterOperandAccess::Def)
        || row.operands[0].class != value_class
        || row.operands[1].class != output_class
        || !row.implicit_uses.is_empty()
        || !row.implicit_defs.is_empty()
        || !row.clobbers.is_empty()
        || row.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
    {
        return Err(mismatch());
    }
    Ok(row)
}

pub fn declares_pair(
    row: &RegisterInstructionConstraint,
    first_access: RegisterOperandAccess,
    second_access: RegisterOperandAccess,
) -> bool {
    let [first, second] = row.operands.as_slice() else {
        return false;
    };
    first.operand == 0
        && first.access == first_access
        && second.operand == 1
        && second.access == second_access
}

// Matches a clean two-operand instruction (`Use` at 0, `second_access` at 1) free of
// implicit registers, clobbers, fixed views, tied operands, or early clobbers.
pub fn carrier_pair(
    instruction: &SelectedInstruction,
    second_access: RegisterOperandAccess,
) -> Option<(&SelectedOperand, &SelectedOperand)> {
    let [first, second] = instruction.operands.as_slice() else {
        return None;
    };
    if !instruction.implicit_uses.is_empty()
        || !instruction.implicit_defs.is_empty()
        || !instruction.clobbers.is_empty()
        || first.operand != 0
        || first.access != RegisterOperandAccess::Use
        || second.operand != 1
        || second.access != second_access
        || instruction.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
    {
        return None;
    }
    Some((first, second))
}

// Worst-case work-budget components for backward/forward cone dataflow over a function's CFG.
pub struct ConePropagation {
    pub function_scan: usize, // Linear pass over all instructions plus one step per block.
    pub edge_count: usize,    // Total intra-function CFG edges across all terminators.
    pub elements: usize,      // Lattice elements: one `last_event` site per block plus `Unknown`.
    pub per_unit_base: usize, // Worst-case worklist pops and successor-edge propagations per tracked unit.
    pub walk_setup_base: usize, // One-time graph setup cost shared across all tracked units.
}

pub fn cone_propagation<E>(
    function: &SelectedFunction,
    overflow: impl Fn() -> E,
) -> Result<ConePropagation, E> {
    use crate::rewriting::block_edges::terminator_successors;

    let function_scan = function_scan(function).ok_or_else(&overflow)?;
    let mut edge_count = 0usize;
    let mut widest_out = 0usize;
    for block in &function.blocks {
        let mut out_degree = 0usize;
        for successor in terminator_successors(&block.terminator) {
            if function.block_index(successor.block).is_some() {
                out_degree += 1;
            }
        }
        edge_count = edge_count.checked_add(out_degree).ok_or_else(&overflow)?;
        if out_degree > widest_out {
            widest_out = out_degree;
        }
    }
    let block_count = function.blocks.len();
    // Each block contributes at most one `last_event` site plus `Unknown`.
    let elements = block_count.checked_add(1).ok_or_else(&overflow)?;
    let pops = block_count
        .checked_mul(elements.checked_add(1).ok_or_else(&overflow)?)
        .ok_or_else(&overflow)?;
    let per_unit_base = function_scan
        .checked_add(block_count)
        .and_then(|total| total.checked_add(pops))
        .and_then(|total| total.checked_add(pops.checked_mul(widest_out)?.checked_mul(elements)?))
        .ok_or_else(&overflow)?;
    let walk_setup_base = edge_count
        .checked_mul(block_count.checked_add(1).ok_or_else(&overflow)?)
        .and_then(|total| total.checked_add(block_count))
        .and_then(|total| total.checked_add(edge_count))
        .ok_or_else(overflow)?;
    Ok(ConePropagation {
        function_scan,
        edge_count,
        elements,
        per_unit_base,
        walk_setup_base,
    })
}

pub fn plan_function<'source, E>(
    source: &'source impl crate::SelectedProgramView,
    function_index: usize,
    environment: &ValidatedTargetRegisterEnvironment,
    mismatch: impl Fn() -> E + Copy,
) -> Result<(&'source SelectedInstructionPlan, &'source SelectedFunction), E> {
    let plan = source.selected_plan();
    if plan.target != environment.target() {
        return Err(mismatch());
    }
    Ok((plan, function_at(plan, function_index, mismatch())?))
}

#[macro_export]
macro_rules! receipt {
    ($receipt:ident, $source:expr, $proposed:expr $(, $field:ident : $value:expr)* $(,)?) => {
        $receipt {
            source_selected: $source.shared_selected_plan(),
            transformed_selected: std::sync::Arc::clone(&$proposed),
            optimization_unit: $source.optimization_unit_identity(),
            work_schedule: $source.work_schedule_identity(),
            $($field: $value,)*
        }
    };
}

#[macro_export]
macro_rules! sealed {
    ($validated:ident, $receipt:ident, $source:expr, $proposed:expr $(, $field:ident : $value:expr)* $(,)?) => {{
        let transformed = std::sync::Arc::new($proposed);
        $validated {
            receipt: $crate::receipt!($receipt, $source, transformed $(, $field : $value)*),
            transformed,
        }
    }};
}

pub fn instruction(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    row: &RegisterInstructionConstraint,
    registers: &[VirtualRegisterId],
) -> SelectedInstruction {
    SelectedInstruction {
        id,
        kind,
        constraint: row.key,
        operands: selected_instructions::SelectedOperands::from_row_and_registers(
            &row.operands,
            registers,
        ),
        implicit_uses: row.implicit_uses.as_slice().into(),
        implicit_defs: row.implicit_defs.as_slice().into(),
        clobbers: row.clobbers.as_slice().into(),
        provenance: Default::default(),
    }
}

// Checks that `register` appears exactly once across every body instruction, terminator,
// structural binding, case dispatch, and value transport, short-circuiting as soon as a
// second occurrence is seen.
pub fn register_occurs_once(
    function: &selected_instructions::SelectedFunction,
    register: selected_instructions::VirtualRegisterId,
) -> bool {
    use crate::rewriting::block_edges::terminator_successors;
    use selected_instructions::{SelectedStructuralTransport, terminator_instruction};

    let mut occurrences = 0_usize;
    for block in &function.blocks {
        for instruction in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            occurrences += instruction
                .operands
                .iter()
                .filter(|operand| operand.virtual_register == register)
                .count();
            if occurrences > 1 {
                return false;
            }
        }
        for successor in terminator_successors(&block.terminator) {
            occurrences += successor
                .structural_bindings
                .iter()
                .filter(|binding| {
                    matches!(
                        binding.transport,
                        SelectedStructuralTransport::WholeValue { argument, .. }
                        | SelectedStructuralTransport::ScalarReference { base: selected_instructions::SelectedAddressBase::Register(argument), .. }
                        | SelectedStructuralTransport::Address { base: selected_instructions::SelectedAddressBase::Register(argument), .. }
                            if argument == register
                    )
                })
                .count();
            if occurrences > 1 {
                return false;
            }
            if let Some(case) = &successor.structural_case {
                if matches!(
                    case.source,
                    selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. }
                        if pointer == register
                ) {
                    occurrences += 1;
                }
                occurrences +=
                    case.payloads
                        .iter()
                        .filter(|payload| {
                            match &payload.transport {
                        selected_instructions::SelectedCasePayloadTransport::Unused => false,
                        selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            parameter} => *parameter == register,
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter} => *argument == register || *parameter == register}
                        })
                        .count();
                if occurrences > 1 {
                    return false;
                }
            }
            occurrences += successor
                .bindings
                .iter()
                .filter(|binding| match &binding.transport {
                    selected_instructions::SelectedValueTransport::Unused => false,
                    selected_instructions::SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } => *argument == register || *parameter == register,
                })
                .count();
            if occurrences > 1 {
                return false;
            }
        }
    }
    occurrences == 1
}

// When a rewrite deletes body instruction `removed` in `block`, settlements positioned
// strictly after `removed` shift down by one while settlements at or before `removed` stay
// anchored at their original index.
pub fn shifted_boundary_settlements<E>(
    function: &selected_instructions::SelectedFunction,
    block: selected_instructions::SelectedBlockId,
    removed: usize,
    source_mismatch: impl Fn() -> E,
    overflow: impl Fn() -> E,
) -> Result<Vec<selected_instructions::SelectedBoundarySettlement>, E> {
    let body = function
        .block(block)
        .ok_or_else(&source_mismatch)?
        .instructions
        .len();
    let mut shifted = function.boundary_settlements.clone();
    for settlement in &mut shifted {
        if settlement.block != block {
            continue;
        }
        let position = settlement.instruction_index as usize;
        if position > body {
            return Err(source_mismatch());
        }
        if position > removed {
            settlement.instruction_index = u32::try_from(position - 1).map_err(|_| overflow())?;
        }
    }
    Ok(shifted)
}

pub fn constant_fold_steps<E>(
    plan: &selected_instructions::SelectedInstructionPlan,
    function: &selected_instructions::SelectedFunction,
    implicit_uses: usize,
    flag_universe: usize,
    surface: usize,
    defs: usize,
    overflow: impl Fn() -> E + Copy,
) -> Result<usize, E> {
    let cone = crate::rewriting::cone_propagation(function, overflow)?;
    let per_unit = Some(cone.per_unit_base)
        .and_then(|total| total.checked_add(flag_universe.checked_add(surface)?.checked_add(defs)?))
        .ok_or_else(overflow)?;
    let walk_setup = Some(cone.walk_setup_base)
        .and_then(|total| total.checked_add(flag_universe))
        .and_then(|total| total.checked_add(surface))
        .ok_or_else(overflow)?;
    let function_scan = cone.function_scan;
    let reach_scan = implicit_uses
        .checked_mul(per_unit)
        .and_then(|total| total.checked_add(walk_setup))
        .ok_or_else(overflow)?;
    crate::rewriting::rewrite_scan(plan, function)
        .and_then(|total| {
            total
                .checked_add(function_scan.checked_mul(2)?)?
                .checked_add(reach_scan)
        })
        .ok_or_else(overflow)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PreAllocationPolicy {
    enabled: u32, // Bitmask of enabled pre-allocation rewrites; bit positions are part of `canonical_bits()`.
}

impl PreAllocationPolicy {
    const SAME_BLOCK_COPY_I64_BIT: u32 = 1 << 0;
    const REDUNDANT_EXTENSION_BIT: u32 = 1 << 1;
    const ADDRESS_FOLD_BIT: u32 = 1 << 2;
    const CONSTANT_BOOLEAN_BIT: u32 = 1 << 3;
    const CONSTANT_BRANCH_BIT: u32 = 1 << 4;
    const DEAD_COMPARE_BIT: u32 = 1 << 5;
    const REDUNDANT_COMPARE_BIT: u32 = 1 << 6;
    const EQUIVALENT_COMPARE_BIT: u32 = 1 << 7;
    const COPIED_CALL_OPERAND_BIT: u32 = 1 << 8;
    const STORED_LOAD_FORWARDING_BIT: u32 = 1 << 9;

    pub const SAME_BLOCK_COPY_I64: Self = Self {
        enabled: Self::SAME_BLOCK_COPY_I64_BIT,
    };

    pub const REDUNDANT_EXTENSION: Self = Self {
        enabled: Self::REDUNDANT_EXTENSION_BIT,
    };

    pub const ADDRESS_FOLD: Self = Self {
        enabled: Self::ADDRESS_FOLD_BIT,
    };

    pub const CONSTANT_BOOLEAN: Self = Self {
        enabled: Self::CONSTANT_BOOLEAN_BIT,
    };

    pub const CONSTANT_BRANCH: Self = Self {
        enabled: Self::CONSTANT_BRANCH_BIT,
    };

    pub const DEAD_COMPARE: Self = Self {
        enabled: Self::DEAD_COMPARE_BIT,
    };

    pub const REDUNDANT_COMPARE: Self = Self {
        enabled: Self::REDUNDANT_COMPARE_BIT,
    };

    pub const EQUIVALENT_COMPARE: Self = Self {
        enabled: Self::EQUIVALENT_COMPARE_BIT,
    };

    pub const COPIED_CALL_OPERAND: Self = Self {
        enabled: Self::COPIED_CALL_OPERAND_BIT,
    };

    pub const STORED_LOAD_FORWARDING: Self = Self {
        enabled: Self::STORED_LOAD_FORWARDING_BIT,
    };

    pub const fn empty() -> Self {
        Self { enabled: 0 }
    }

    pub const fn union(self, other: Self) -> Self {
        Self {
            enabled: self.enabled | other.enabled,
        }
    }

    pub const fn contains(self, other: Self) -> bool {
        self.enabled & other.enabled == other.enabled
    }

    pub const fn canonical_bits(self) -> u32 {
        self.enabled
    }
}
