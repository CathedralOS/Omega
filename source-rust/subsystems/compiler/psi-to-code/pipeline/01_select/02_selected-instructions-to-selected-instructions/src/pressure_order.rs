// Pressure-driven reordering and reassociation for closed reductions of direct
// scalar call results. In a single-block function that calls several scalar
// machines and then folds their results with one homogeneous 64-bit unsigned
// reduction (`BitwiseXorI64`, `BitwiseOrI64`, `BitwiseAndI64`,
// `WrappingAddI64`, `WrappingMultiplyI64`, or `WrappingSubtractI64`), keeping
// every call result alive until the trailing fold creates unnecessary live
// values across calls. `apply` plans a candidate with `plan_with_scratch`
// (optionally sorting commutative leaves by producer position and/or hoisting
// each reduction step to `ready + 1`), validates it with the independent
// `certificate::valid_with_scratch` check while instruction IDs still name the
// original rows, accepts only when neither peak live count nor call crossings
// regress, and finally compacts IDs via `renumber_function`. When
// `mode.reassociate` is enabled, any remaining budget is offered to
// `feedback::plan` for loop-carried XOR input exchanges.
//
// The independent DAG scheduler handles scalar and packed integer windows
// within any block. It checks a permutation certificate, then requires a
// lower peak in the pressured bank with no regression in the other bank.
// The separate call rewrite only handles closed, single-block, direct-call
// scalar reductions (no memory accesses, outgoing stack arguments, boundary
// settlements, or foreign calls) and never converts checked, saturating, or
// floating-point operations into wrapping machine-word ops. Offline
// interaction/predicate models (`interactions.rs`, `predicates.rs`) stay behind
// test gates.

use optimization_core::OptimizationWorkBudget;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedCallTarget, SelectedFunction, SelectedInstruction, SelectedInstructionKind as Kind,
    SelectedTerminator, VirtualRegisterId, VirtualRegisterOrigin, compaction::renumber_function,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

#[path = "pressure_order/certificate.rs"]
mod certificate;
#[path = "pressure_order/dag.rs"]
mod dag;
#[path = "pressure_order/discovery.rs"]
mod discovery;
#[path = "pressure_order/feedback.rs"]
mod feedback;
#[cfg(test)]
#[path = "pressure_order/interactions.rs"]
mod interactions;
#[cfg(test)]
#[path = "pressure_order/predicates.rs"]
mod predicates;
pub(crate) use dag::Capacity;
#[cfg(test)]
#[path = "pressure_order/tests.rs"]
pub(crate) mod tests;

const DEFINED_BIT: u32 = 1u32 << 31;
const USE_COUNT_MASK: u32 = !DEFINED_BIT;
const NO_DEFINITION: u32 = u32::MAX;

/// Leave room for address, copy and legalization temporaries in the
/// baseline banks. The admitted register environment can lower either limit.
pub(crate) fn scheduling_limits(target: target::NativeTarget) -> (u16, u16) {
    use target::Architecture;
    match target.architecture {
        Architecture::X86_64 => (14, 14),
        Architecture::Aarch64 => (28, 30),
        Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Riscv64 => (0, 0),
    }
}

#[derive(Default)]
struct PressureOrderScratch {
    // Per-vreg packed state: bit 31 (`DEFINED_BIT`) = defined flag, low 31 bits = use count.
    reg_state: Vec<u32>,
    // Per-vreg `u32` auxiliary slot (`NO_DEFINITION` / `NO_SOURCE` sentinel): definition row
    // in `plan_with_scratch`, source call ID in `certificate::valid_with_scratch`.
    reg_aux: Vec<u32>,
    leaves: Vec<VirtualRegisterId>, // Original leaf vregs extracted from the reduction chain.
    inputs: Vec<(u32, VirtualRegisterId)>, // `(definition_row, leaf_vreg)` pairs, sorted when reassociating.
    before_leaves: Vec<u32>, // Sorted call-ID signature of the original function for `certificate`.
    candidate_leaves: Vec<u32>, // Sorted call-ID signature of the candidate function for `certificate`.
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Mode {
    pub(crate) schedule: bool, // Hoist each reduction step to `ready + 1` as soon as its operands are defined.
    pub(crate) reassociate: bool, // Sort commutative leaves by definition order (and enable `feedback::plan`).
}

#[cfg(test)]
impl Mode {
    fn parse(name: &str) -> Option<Self> {
        let (schedule, reassociate) = match name {
            "ready" => (true, false),
            "algebra" => (false, true),
            "combined" => (true, true),
            _ => return None,
        };
        Some(Self {
            schedule,
            reassociate,
        })
    }
}

#[cfg(test)]
fn apply(functions: &mut [SelectedFunction], mode: Mode, budget: OptimizationWorkBudget) -> usize {
    apply_with_capacity(functions, mode, budget, |_| None).len()
}

#[cfg(test)]
pub(crate) fn apply_with_capacity(
    functions: &mut [SelectedFunction],
    mode: Mode,
    budget: OptimizationWorkBudget,
    capacity: impl Fn(&SelectedFunction) -> Option<Capacity>,
) -> Vec<semantic_vocabulary::MachineId> {
    apply_observing_changes(functions, mode, budget, capacity, |_, _| {})
}

pub(crate) fn apply_observing_changes(
    functions: &mut [SelectedFunction],
    mode: Mode,
    budget: OptimizationWorkBudget,
    capacity: impl Fn(&SelectedFunction) -> Option<Capacity>,
    mut before_commit: impl FnMut(&SelectedFunction, &SelectedFunction),
) -> Vec<semantic_vocabulary::MachineId> {
    if mode.reassociate && worker_budget::event_report_enabled() {
        discovery::report(functions);
    }
    let mut changed = Vec::new();
    let mut remaining = budget.commits();
    let mut visits = budget.rule_evaluations();
    let mut candidates = budget.candidates();
    let mut checks = budget.validation_steps();
    let mut scratch = PressureOrderScratch::default();
    for original in functions.iter_mut() {
        let record = |reason: &str| {
            worker_budget::record_event(
                original.machine.get(),
                format_args!(
                    "{} {reason} blocks={} calls={}",
                    if mode.schedule { "schedule" } else { "reduce" },
                    original.blocks.len(),
                    original.calls.len()
                ),
            )
        };
        if remaining == 0 || candidates == 0 || visits == 0 {
            break;
        }
        visits -= 1;
        // Only a closed reduction may cross a call. The block-local DAG
        // pass below visits the whole batch independently of this shape.
        if original.blocks.len() != 1 || original.calls.len() < 2 {
            record("shape");
            continue;
        }
        let length = original.blocks[0].instructions.len();
        let extent = (length + original.virtual_registers.len()) as u64;
        if extent > visits || extent > checks {
            record("size_or_budget");
            continue;
        }
        visits -= extent;
        candidates -= 1;
        let Some((mut candidate, _, _, regrouped, _)) =
            plan_with_scratch(original, mode, &mut scratch)
        else {
            record("no_plan");
            continue;
        };
        checks -= extent;
        // This checker observes unrenumbered IDs, including every frozen row.
        if !certificate::valid_with_scratch(
            original,
            &candidate,
            regrouped,
            mode.schedule,
            &mut scratch,
        ) {
            record("invalid");
            continue;
        }
        let old = cost_with_scratch(original, &mut scratch.reg_state);
        let new = cost_with_scratch(&candidate, &mut scratch.reg_state);
        if new.peak > old.peak
            || new.crossings > old.crossings
            || (mode.schedule && new.peak == old.peak && new.crossings == old.crossings)
        {
            record("pressure");
            continue;
        }
        record("accepted");
        renumber_function(&mut candidate);
        changed.push(original.machine);
        before_commit(original, &candidate);
        *original = candidate;
        remaining -= 1;
    }
    // Keep the existing call reductions first. Loop candidates spend only
    // the remaining budget and never change a single-block leaf.
    if mode.reassociate {
        for index in 0..functions.len() {
            if remaining == 0 || candidates == 0 || visits == 0 || checks == 0 {
                break;
            }
            visits -= 1;
            let original = &functions[index];
            let Some(extent) = feedback::extent(original) else {
                continue;
            };
            if extent > visits || extent > checks {
                continue;
            }
            visits -= extent;
            candidates -= 1;
            checks -= extent;
            if let Some(candidate) = feedback::plan(original, functions) {
                worker_budget::record_event(
                    original.machine.get(),
                    format_args!("reduce xor_feedback"),
                );
                changed.push(original.machine);
                before_commit(original, &candidate);
                functions[index] = candidate;
                remaining -= 1;
            }
        }
    }
    if mode.schedule {
        for function in functions {
            if remaining == 0 || candidates == 0 || visits == 0 || checks == 0 {
                break;
            }
            visits -= 1;
            let registers = function.virtual_registers.len();
            if registers < 2
                || !function.boundary_settlements.is_empty()
                || !function.normalized_foreign_calls.is_empty()
            {
                continue;
            }
            let extent = registers
                + function.blocks.len()
                + function
                    .blocks
                    .iter()
                    .map(|block| block.instructions.len())
                    .sum::<usize>();
            if extent as u64 > visits {
                continue;
            }
            visits -= extent as u64;
            if let Some(limit) = capacity(function)
                && dag::schedule(function, &limit, &mut visits, &mut checks, &mut candidates)
            {
                changed.push(function.machine);
                remaining -= 1;
            }
        }
    }
    changed
}

// Measure cuts between instructions with scalar operands, counting a live
// value once. A call's crossings exclude its dying arguments and new result.
struct Cost {
    peak: usize,      // Maximum simultaneously live vregs at any instruction boundary.
    crossings: usize, // Sum of live vregs carried across every `CallScalar` instruction.
}

#[cfg(test)]
fn cost(function: &SelectedFunction) -> Cost {
    let mut reg_state = Vec::new();
    cost_with_scratch(function, &mut reg_state)
}

fn cost_with_scratch(function: &SelectedFunction, reg_state: &mut Vec<u32>) -> Cost {
    reg_state.clear();
    reg_state.resize(function.virtual_registers.len(), 0);
    for row in function.instructions_and_terminators() {
        for value in row.vreg_uses() {
            let slot = &mut reg_state[value.0 as usize];
            let count = (*slot & USE_COUNT_MASK)
                .checked_add(1)
                .filter(|&count| count <= USE_COUNT_MASK)
                .expect("virtual register use count fits in 31 bits");
            *slot = (*slot & DEFINED_BIT) | count;
        }
        for value in row.vreg_defs() {
            reg_state[value.0 as usize] |= DEFINED_BIT;
        }
    }
    let mut live = reg_state
        .iter()
        .filter(|&&state| (state & USE_COUNT_MASK) > 0 && (state & DEFINED_BIT) == 0)
        .count();
    let mut result = Cost {
        peak: live,
        crossings: 0,
    };
    for row in function.instructions_and_terminators() {
        for value in row.vreg_uses() {
            let slot = &mut reg_state[value.0 as usize];
            let remaining = (*slot & USE_COUNT_MASK) - 1;
            *slot = (*slot & DEFINED_BIT) | remaining;
            if remaining == 0 {
                live -= 1;
            }
        }
        if matches!(row.kind, Kind::CallScalar { .. }) {
            result.crossings += live;
        }
        for value in row.vreg_defs() {
            live += usize::from((reg_state[value.0 as usize] & USE_COUNT_MASK) != 0);
        }
        result.peak = result.peak.max(live);
    }
    result
}

// The closed region admits only opaque direct scalar calls, their register
// preparation and one left fold. No speculative evaluation, memory or branches.
fn direct_calls(function: &SelectedFunction) -> bool {
    let mut contracts = function.calls.iter();
    for row in function.instructions() {
        if let Kind::CallScalar { target } = row.kind {
            let SelectedCallTarget::Machine(machine) = target else {
                return false;
            };
            let Some(contract) = contracts.next() else {
                return false;
            };
            let call = &contract.call;
            if contract.instruction != row.id
                || !matches!(
                    contract.owner,
                    target_vocabulary::CallSiteOwner::Operation(_)
                )
                || !matches!(call.target,target_vocabulary::AbstractCallTarget::Machine(callee) if callee==machine)
                || !contract.ownership.is_empty()
                || !contract.inline_path.is_empty()
                || !call.access_bindings.is_empty()
                || !call.descriptor_origins.is_empty()
                || call.structural_result.is_some()
                || call.suspension_crossing.is_some()
                || !call.claim_transfers.is_empty()
                || !call.requirement_obligations.is_empty()
                || !call.crash_continuations.is_empty()
                || !call.arguments.iter().all(|argument| {
                    matches!(
                        argument,
                        target_vocabulary::LegalizedScalarArgument::Scalar { .. }
                    )
                })
            {
                return false;
            }
        }
    }
    contracts.next().is_none()
}

fn reduction(row: &SelectedInstruction) -> bool {
    matches!(
        row.kind,
        Kind::BitwiseXorI64
            | Kind::BitwiseOrI64
            | Kind::BitwiseAndI64
            | Kind::WrappingAddI64
            | Kind::WrappingMultiplyI64
            | Kind::WrappingSubtractI64
    )
}

fn movable(row: &SelectedInstruction, function: &SelectedFunction) -> bool {
    let [left, right, result] = row.operands.as_slice() else {
        return false;
    };
    let word = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    row.implicit_uses.is_empty()
        && row.implicit_defs.is_empty()
        && row.provenance.edges_slice().is_empty()
        && !row.provenance.has_any_obligations()
        && row.provenance.work_settles_only_claimed_sites()
        && left.access == RegisterOperandAccess::Use
        && right.access == RegisterOperandAccess::Use
        && result.access == RegisterOperandAccess::Def
        && row.operands.iter().enumerate().all(|(index, operand)| {
            let register = &function.virtual_registers[operand.virtual_register.0 as usize];
            operand.operand as usize == index
                && operand.fixed_view.is_none()
                && operand.tied_to.is_none()
                && !operand.early_clobber
                && operand.class == result.class
                && register.class == result.class
                && register.scalar_type == word
                && register.entry_fixed_view.is_none()
        })
}

// The selected opcode defines exact machine-word semantics. This whitelist
// never converts an exact, checked, saturating or floating operation into one.
#[cfg(test)]
fn plan(
    function: &SelectedFunction,
    mode: Mode,
) -> Option<(SelectedFunction, usize, usize, bool, usize)> {
    let mut scratch = PressureOrderScratch::default();
    plan_with_scratch(function, mode, &mut scratch)
}

fn plan_with_scratch(
    function: &SelectedFunction,
    mode: Mode,
    scratch: &mut PressureOrderScratch,
) -> Option<(SelectedFunction, usize, usize, bool, usize)> {
    let block = &function.blocks[0];
    if !matches!(&block.terminator,SelectedTerminator::Return {instruction,..} if matches!(instruction.kind, Kind::ReturnScalar))
        || !function.memory_accesses.is_empty()
        || !function.outgoing_arguments.is_empty()
        || !function.boundary_settlements.is_empty()
        || !function.normalized_foreign_calls.is_empty()
        || !function.ids_are_positions()
        || !direct_calls(function)
    {
        return None;
    }
    let rows = &block.instructions;
    let start = rows.iter().position(reduction)?;
    let end = start
        + rows[start..]
            .iter()
            .take_while(|row| row.kind == rows[start].kind)
            .count();
    if end - start < 2
        || !rows[..start].iter().all(|row| {
            matches!(
                row.kind,
                Kind::CallScalar { .. } | Kind::CopyI64 | Kind::MaterializeI64 { .. }
            )
        })
        || !rows[end..]
            .iter()
            .all(|row| matches!(row.kind, Kind::CopyI64))
    {
        return None;
    }
    let vreg_count = function.virtual_registers.len();
    let definitions = &mut scratch.reg_aux;
    definitions.clear();
    definitions.resize(vreg_count, NO_DEFINITION);
    let uses = &mut scratch.reg_state;
    uses.clear();
    uses.resize(vreg_count, 0);
    for (position, row) in function.instructions_and_terminators().enumerate() {
        let pos_u32 = u32::try_from(position)
            .ok()
            .filter(|&row_position| row_position != NO_DEFINITION)?;
        for value in row.vreg_uses() {
            let slot = uses.get_mut(value.0 as usize)?;
            *slot = slot.checked_add(1)?;
        }
        for value in row.vreg_defs() {
            let index = value.0 as usize;
            let def_slot = definitions.get_mut(index)?;
            if *uses.get(index)? != 0 || *def_slot != NO_DEFINITION {
                return None;
            }
            *def_slot = pos_u32;
        }
    }
    let chain = &rows[start..end];
    if !chain.iter().all(|row| movable(row, function)) {
        return None;
    }
    let leaves = &mut scratch.leaves;
    leaves.clear();
    let subtraction = rows[start].kind == Kind::WrappingSubtractI64;
    let mut previous = None;
    for row in chain {
        let left = row.operands[0].virtual_register;
        let right = row.operands[1].virtual_register;
        if let Some(partial) = previous {
            if partial != left && (subtraction || partial != right) {
                return None;
            }
            leaves.push(if partial == left { right } else { left });
        } else {
            leaves.extend([left, right]);
        }
        let result = row.operands[2].virtual_register;
        if uses[result.0 as usize] != 1 {
            return None;
        }
        previous = Some(result);
    }
    // Each new operation must replace dying words. In particular a ready
    // result with two shared inputs could increase pressure across a call.
    let inputs = &mut scratch.inputs;
    inputs.clear();
    for &leaf in leaves.iter() {
        let def_pos = definitions[leaf.0 as usize];
        if def_pos == NO_DEFINITION {
            return None;
        }
        let position = def_pos as usize;
        if position >= start || uses[leaf.0 as usize] != 1 {
            return None;
        }
        let mut producer = &rows[position];
        if matches!(producer.kind, Kind::CopyI64) {
            let source = producer.vreg_uses().next()?;
            if uses[source.0 as usize] != 1 {
                return None;
            }
            let source_position = definitions[source.0 as usize];
            if source_position == NO_DEFINITION {
                return None;
            }
            producer = &rows[source_position as usize];
        }
        if !matches!(producer.kind, Kind::CallScalar { .. }) {
            return None;
        }
        inputs.push((def_pos, leaf));
    }
    if mode.reassociate {
        // ((a - b) - c) mod 2^64 = a - (b + c) mod 2^64. Only the
        // subtrahends commute. Preserve the initial positive term.
        inputs[usize::from(subtraction)..].sort_by_key(|&(position, _)| position);
    }
    let regrouped = inputs
        .iter()
        .zip(leaves.iter())
        .any(|(input, leaf)| input.1 != *leaf);
    let mut result = function.clone();
    let mut schedule = Vec::with_capacity(rows.len());
    let mut cursor = 0;
    let mut moved = 0;
    let mut ready = inputs[0].0 as usize;
    for (index, original) in chain.iter().enumerate() {
        let mut row = original.clone();
        if regrouped {
            row.operands[0].virtual_register = if index == 0 {
                inputs[0].1
            } else {
                chain[index - 1].operands[2].virtual_register
            };
            row.operands[1].virtual_register = inputs[index + 1].1;
            if index + 1 < chain.len() {
                // A regrouped partial sum no longer denotes the old source
                // value. Its register is scratch. Keep the original operation
                // attribution, work and final result binding intact.
                let register =
                    &mut result.virtual_registers[row.operands[2].virtual_register.0 as usize];
                register.origin = VirtualRegisterOrigin::InstructionScratch {
                    instruction: row.id,
                    operand: 2,
                };
                register.definition_site = None;
            }
        }
        ready = ready.max(inputs[index + 1].0 as usize);
        let insert = if mode.schedule { ready + 1 } else { start };
        schedule.extend_from_slice(&rows[cursor..insert]);
        cursor = insert;
        if insert < start {
            moved += 1;
        }
        schedule.push(row);
    }
    if moved == 0 && !regrouped {
        return None;
    }
    schedule.extend_from_slice(&rows[cursor..start]);
    schedule.extend_from_slice(&rows[end..]);
    result.blocks[0].instructions = schedule;
    Some((result, start, inputs.len(), regrouped, moved))
}
