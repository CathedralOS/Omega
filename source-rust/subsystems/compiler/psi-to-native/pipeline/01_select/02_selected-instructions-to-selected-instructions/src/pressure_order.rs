//! Research only. Price scheduling and regrouping independently on the same
//! selected input. Normal compilation has neither this code nor its controls.
use std::io::Write;
use std::sync::Arc;

use optimization_core::OptimizationWorkBudget;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedCallTarget, SelectedFunction, SelectedInstruction, SelectedInstructionKind as Kind,
    SelectedProgram, SelectedTerminator, VirtualRegisterOrigin, compaction::renumber_function,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

#[path = "pressure_order/certificate.rs"]
mod certificate;
#[cfg(test)]
#[path = "pressure_order/tests.rs"]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Mode {
    schedule: bool,
    reassociate: bool,
}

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

pub(super) fn experiment(program: &mut SelectedProgram, budget: OptimizationWorkBudget) {
    let Some(directory) = std::env::var_os("OMEGA_ALLOCATION_DIR") else {
        return;
    };
    // The optional trace is a diagnostic for examining declined shapes. It
    // never supplies input to a transformation or modifies the work budget.
    if std::env::var_os("OMEGA_PRESSURE_TRACE").is_some() {
        let mut output =
            std::fs::File::create(std::path::Path::new(&directory).join("selected.txt")).unwrap();
        writeln!(output, "{budget:?}").unwrap();
        for function in program.plan.functions.iter().take(256) {
            if function.calls.len() < 2
                || function.blocks.len() != 1
                || function.virtual_registers.len() > 4096
                || function.blocks[0].instructions.len() > 1024
            {
                continue;
            }
            writeln!(
                output,
                "machine {:?} {} blocks {} calls",
                function.machine,
                function.blocks.len(),
                function.calls.len()
            )
            .unwrap();
            writeln!(output, "ids {} memory {} outgoing {} settlements {} direct {} plan {:?} first contract {:?}", function.ids_are_positions(), function.memory_accesses.len(), function.outgoing_arguments.len(),function.boundary_settlements.len(),direct_calls(function), plan(function, Mode::parse("combined").unwrap()).map(|(candidate,_,_,regrouped,_)|certificate::valid(function,&candidate,regrouped,true)),function.calls.first()).unwrap();
            for value in &function.virtual_registers {
                writeln!(output, "{value:?}").unwrap();
            }
            for row in function.instructions_and_terminators() {
                writeln!(output, "{row:?}").unwrap();
            }
        }
    }
    let Some(mode) = std::env::var("OMEGA_ORDER_RESEARCH")
        .ok()
        .and_then(|name| Mode::parse(&name))
    else {
        return;
    };
    let mut remaining = budget.commits().min(64);
    let mut visits = budget.rule_evaluations().min(65_536);
    let mut candidates = budget.candidates().min(256);
    let mut checks = budget.validation_steps().min(65_536);
    let mut evidence = std::env::var_os("OMEGA_ALLOCATION_TIMING_ONLY").is_none().then(|| {
        let mut file = std::fs::File::create(std::path::Path::new(&directory).join("ordering.csv")).unwrap();
        writeln!(file, "machine,operator,terms,reassociated,moved,old_peak,new_peak,old_crossings,new_crossings").unwrap();
        file
    });
    for index in 0..program.plan.functions.len() {
        if remaining == 0 || candidates == 0 || visits == 0 {
            break;
        }
        visits -= 1;
        let original = &program.plan.functions[index];
        if original.blocks.len() != 1 || original.calls.len() < 2 || original.calls.len() > 128 {
            continue;
        }
        let length = original.blocks[0].instructions.len();
        let extent = (length + original.virtual_registers.len()) as u64;
        if length > 1024 || extent > 4096 || extent > visits || extent > checks {
            continue;
        }
        visits -= extent;
        candidates -= 1;
        let Some((mut candidate, first, terms, regrouped, moved)) = plan(original, mode) else {
            continue;
        };
        checks -= extent;
        // This checker observes unrenumbered IDs, including every frozen row.
        if !certificate::valid(original, &candidate, regrouped, mode.schedule) {
            continue;
        }
        let old = cost(original);
        let new = cost(&candidate);
        if new.peak > old.peak || new.crossings > old.crossings {
            continue;
        }
        if let Some(output) = &mut evidence {
            writeln!(
                output,
                "{},{:?},{terms},{regrouped},{moved},{},{},{},{}",
                original.machine.get(),
                original.blocks[0].instructions[first].kind,
                old.peak,
                new.peak,
                old.crossings,
                new.crossings
            )
            .unwrap();
        }
        renumber_function(&mut candidate);
        Arc::make_mut(&mut program.plan).functions[index] = candidate;
        remaining -= 1;
    }
}

// Measure cuts between instructions with scalar operands, counting a live
// value once. A call's crossings exclude its dying arguments and new result.
struct Cost {
    peak: usize,
    crossings: usize,
}

fn cost(function: &SelectedFunction) -> Cost {
    let mut uses = vec![0usize; function.virtual_registers.len()];
    let mut defined = vec![false; uses.len()];
    for row in function.instructions_and_terminators() {
        for value in row.vreg_uses() {
            uses[value.0 as usize] += 1;
        }
        for value in row.vreg_defs() {
            defined[value.0 as usize] = true;
        }
    }
    let mut live = uses
        .iter()
        .zip(defined)
        .filter(|(count, local)| **count > 0 && !*local)
        .count();
    let mut result = Cost {
        peak: live,
        crossings: 0,
    };
    for row in function.instructions_and_terminators() {
        for value in row.vreg_uses() {
            let count = &mut uses[value.0 as usize];
            *count -= 1;
            if *count == 0 {
                live -= 1;
            }
        }
        if matches!(row.kind, Kind::CallScalar { .. }) {
            result.crossings += live;
        }
        for value in row.vreg_defs() {
            live += usize::from(uses[value.0 as usize] != 0);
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
                || !matches!(call.target,target_vocabulary::NativeCallTarget::Machine(callee) if callee==machine)
                || !contract.ownership.is_empty()
                || contract.inlined_from_callee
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
    )
}

fn movable(row: &SelectedInstruction, function: &SelectedFunction) -> bool {
    let [left, right, result] = row.operands.as_slice() else {
        return false;
    };
    let word = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    row.implicit_uses.is_empty()
        && row.implicit_defs.is_empty()
        && row.provenance.edges.is_empty()
        && row.provenance.obligations.is_empty()
        && row.provenance.work_settles_only_claimed_sites()
        && left.access == RegisterOperandAccess::Use
        && right.access == RegisterOperandAccess::Use
        && result.access == RegisterOperandAccess::Def
        && row.operands.iter().enumerate().all(|(index, operand)| {
            let register = &function.virtual_registers[operand.virtual_register.0 as usize];
            operand.operand as usize == index
                && operand.fixed_view.is_none()
                && operand.tied_to.is_none()
                && operand.class == result.class
                && register.class == result.class
                && register.scalar_type == word
                && register.entry_fixed_view.is_none()
        })
}

// The selected opcode defines exact machine-word semantics. This whitelist
// never converts an exact, checked, saturating or floating operation into one.
fn plan(
    function: &SelectedFunction,
    mode: Mode,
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
        || end - start > 127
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
    let mut definitions = vec![None; function.virtual_registers.len()];
    let mut uses = vec![0usize; definitions.len()];
    for (position, row) in function.instructions_and_terminators().enumerate() {
        for value in row.vreg_uses() {
            *uses.get_mut(value.0 as usize)? += 1;
        }
        for value in row.vreg_defs() {
            let index = value.0 as usize;
            if *uses.get(index)? != 0 || definitions.get_mut(index)?.replace(position).is_some() {
                return None;
            }
        }
    }
    let chain = &rows[start..end];
    if !chain.iter().all(|row| movable(row, function)) {
        return None;
    }
    let mut leaves = Vec::with_capacity(chain.len() + 1);
    let mut previous = None;
    for row in chain {
        let left = row.operands[0].virtual_register;
        let right = row.operands[1].virtual_register;
        if let Some(partial) = previous {
            if partial != left && partial != right {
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
    let mut inputs = Vec::with_capacity(leaves.len());
    for &leaf in &leaves {
        let position = definitions[leaf.0 as usize]?;
        if position >= start || uses[leaf.0 as usize] != 1 {
            return None;
        }
        let mut producer = &rows[position];
        if matches!(producer.kind, Kind::CopyI64) {
            let source = producer.vreg_uses().next()?;
            if uses[source.0 as usize] != 1 {
                return None;
            }
            producer = &rows[definitions[source.0 as usize]?];
        }
        if !matches!(producer.kind, Kind::CallScalar { .. }) {
            return None;
        }
        inputs.push((position, leaf));
    }
    if mode.reassociate {
        inputs.sort_by_key(|&(position, _)| position);
    }
    let regrouped = inputs
        .iter()
        .zip(&leaves)
        .any(|(input, leaf)| input.1 != *leaf);
    let mut result = function.clone();
    let mut schedule = Vec::with_capacity(rows.len());
    let mut cursor = 0;
    let mut moved = 0;
    let mut ready = inputs[0].0;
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
        ready = ready.max(inputs[index + 1].0);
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
