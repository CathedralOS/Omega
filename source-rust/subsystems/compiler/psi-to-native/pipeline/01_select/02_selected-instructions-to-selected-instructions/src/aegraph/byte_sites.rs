//! Opt-in inventory of the two selected plans and each graph invocation.
//! A visit names its own instruction ordinals. IDs can be renumbered between
//! passes, and independent functions can be optimized on different threads.
use super::{
    Architecture, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    terminator_instruction,
};
use selected_instructions::SelectedInstructionPlan;
use std::fmt::Write;
use std::sync::atomic::{AtomicUsize, Ordering};

fn next() -> usize {
    static SERIAL: AtomicUsize = AtomicUsize::new(0);
    SERIAL.fetch_add(1, Ordering::Relaxed)
}

fn enabled() -> bool {
    std::env::var_os("OMEGA_DAG_COVERAGE").is_some()
}

// In each function the terminator closes a block. Retain the stage-local
// instruction ID and all claimed operation IDs even for excluded sites.
fn roster(
    function: &SelectedFunction,
    classify: impl Fn(bool, &SelectedInstruction) -> char,
) -> String {
    let mut sites = String::new();
    for block in &function.blocks {
        let settled = function
            .boundary_settlements
            .iter()
            .any(|row| row.block == block.id);
        let terminator = terminator_instruction(&block.terminator);
        for instruction in block.instructions.iter().chain([terminator]) {
            let kind = if std::ptr::eq(instruction, terminator) {
                't'
            } else {
                classify(settled, instruction)
            };
            write!(sites, "{kind}{}", instruction.id.0).unwrap();
            for operation in &instruction.provenance.operations {
                write!(sites, ".{}", operation.get()).unwrap();
            }
            sites.push(',');
        }
    }
    sites
}

pub(crate) struct Stage(Option<usize>);

impl Stage {
    pub(crate) fn begin(plan: &SelectedInstructionPlan) -> Self {
        Self(enabled().then(|| snapshot(plan, None)))
    }

    pub(crate) fn finish(self, plan: &SelectedInstructionPlan) {
        if let Some(input) = self.0 {
            snapshot(plan, Some(input));
        }
    }
}

fn snapshot(plan: &SelectedInstructionPlan, input: Option<usize>) -> usize {
    let serial = next();
    let owner = input.unwrap_or(serial);
    let architecture = plan.target.architecture;
    let instructions = plan.instruction_count();
    let functions = plan.functions.len();
    eprintln!("DAGSTAGE1 {serial} {owner} {architecture:?} {instructions} {functions}");
    for function in &plan.functions {
        let machine = function.machine.get();
        let sites = roster(function, |_, _| 'i');
        eprintln!("DAGFUNC1 {serial} {machine} {sites}");
    }
    serial
}

fn visit(arch: Architecture, function: &SelectedFunction, sites: String) -> usize {
    let serial = next();
    let machine = function.machine.get();
    eprintln!("DAGPASS1 {serial} {arch:?} {machine} {sites}");
    serial
}

pub(super) fn bypass(arch: Architecture, function: &SelectedFunction, reason: char) {
    if enabled() {
        visit(arch, function, roster(function, |_, _| reason));
    }
}

pub(super) fn inventory(
    arch: Architecture,
    function: &SelectedFunction,
    admitted: impl Fn(&SelectedInstruction) -> bool,
) -> Option<usize> {
    enabled().then(|| {
        let sites = roster(function, |settled, instruction| {
            if settled {
                return 's';
            }
            if !admitted(instruction) {
                return 'b';
            }
            let reads = matches!(instruction.kind, SelectedInstructionKind::SelectI64 { .. });
            match (reads, instruction.clobbers.is_empty()) {
                (true, true) => 'r',
                (true, false) => 'd',
                (false, true) => 'p',
                (false, false) => 'c',
            }
        });
        visit(arch, function, sites)
    })
}
