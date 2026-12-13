//! Isolated measurement on the selected stream before computing liveness.
use selected_instructions::SelectedProgram;

pub(super) fn experiment(
    program: &mut SelectedProgram,
    budget: optimization_core::OptimizationWorkBudget,
) {
    if let Some(folder) = std::env::var_os("OMEGA_PRESSURE_TRACE") {
        use std::io::Write;
        let mut out =
            std::fs::File::create(std::path::Path::new(&folder).join("selected.txt")).unwrap();
        writeln!(out, "{budget:?}").unwrap();
        for function in &program.plan.functions {
            if function.calls.len() < 2 {
                continue;
            }
            writeln!(
                out,
                "machine {:?} {} blocks {} calls",
                function.machine,
                function.blocks.len(),
                function.calls.len()
            )
            .unwrap();
            for value in &function.virtual_registers {
                writeln!(out, "{value:?}").unwrap();
            }
            for row in function.instructions_and_terminators() {
                writeln!(out, "{row:?}").unwrap();
            }
        }
    }
}
