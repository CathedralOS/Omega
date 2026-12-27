// Set OMEGA_LOAN_BENCH=1 and run loan_phase_repetition alone with
// --nocapture so the process-wide kernel count covers just this test.
use std::fmt::Write;
use std::time::Instant;

use artifacts::compile_timings::counters::compile_work_counters;
use worker_budget::ExecutionBudget;

// A captured field supplies repeated call requirements across a mutable call
// into a large closure, with a fresh projected view for each consumer.
fn workload(calls: usize, callees: usize) -> String {
    let mut source = String::from(
        r#"
data Workspace { count: u64; values: [u64; 16]; }
machine consume(values: @[u64], offset: u64, end: u64) -> u64
    requires offset <= end {
    values.length
}
machine parse_range(workspace: @mutable Workspace) {
"#,
    );
    for index in 0..callees {
        writeln!(source, "    update_{index}(workspace);").unwrap();
    }
    source.push_str("}\n");
    for index in 0..callees {
        writeln!(source, "machine update_{index}(workspace: @mutable Workspace) {{ workspace.count = {index}u64; }}").unwrap();
    }
    source.push_str(
        r#"
machine entry(workspace: @mutable Workspace) -> u64 {
    let first: u64 = workspace.count;
    let end: u64 = size_of::<@Workspace>();
    let outcome: u64 = match first <= end && end != 0 {
        true -> {
            parse_range(workspace);
"#,
    );
    for _ in 0..calls {
        source.push_str("            _ = consume(@workspace.values[..], first, end);\n");
    }
    source
        .push_str("            first\n        },\n        false -> end\n    };\n    outcome\n}\n");
    source
}

#[test]
fn borrowed_window_across_layout_calls() {
    let valid = workload(2, 1)
        .replace(
            "parse_range(workspace);",
            "parse_range(workspace); let window: @[u64] = @workspace.values[..];",
        )
        .replace("consume(@workspace.values[..]", "consume(window");
    let invalid = valid.replace(
        "parse_range(workspace); let window: @[u64] = @workspace.values[..];",
        "let window: @[u64] = @workspace.values[..]; parse_range(workspace);",
    );
    let judge = |source: &str| {
        crate::judge(Ok(crate::test_pipeline::lower_entry_with_core(source))).unwrap()
    };
    assert!(matches!(judge(&valid), crate::RouteVerdict::Accepted(_)));
    assert!(
        matches!(judge(&invalid), crate::RouteVerdict::Rejected { conflicts, .. } if !conflicts.is_empty())
    );
}

#[test]
fn layout_reads_observe_the_write_at_each_call() {
    let mut input = crate::test_pipeline::lower_entry_with_core(
        r#"
data Slot { bytes: u64; }
machine consume(bytes: u64) -> u64 requires bytes > 0 { bytes }
machine entry() -> u64 {
    mutable slot: Slot = Slot { bytes: size_of::<@Slot>() };
    _ = consume(slot.bytes);
    slot.bytes = 1;
    _ = consume(slot.bytes);
    slot.bytes = size_of::<@Slot>();
    consume(slot.bytes)
}
"#,
    );
    crate::lowering::side_table_lowering::populate_side_table_proof_scope(
        &mut input,
        semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
        None,
    );
    let module = &input.module;
    let caller = module
        .machines
        .iter()
        .find(|body| body.module_invocations().count() == 3)
        .unwrap();
    let analyses = terminal_semantics::ModuleAnalyses::new(module).unwrap();
    let conditions = terminal_semantics::layout_call_conditions_in(&analyses, caller).unwrap();
    let expected = caller
        .module_invocations()
        .enumerate()
        .filter(|(ordinal, _)| *ordinal != 1)
        .flat_map(|(_, call)| call.inputs.requirement_obligations.iter().copied())
        .collect::<Vec<_>>();
    assert_eq!(expected.len(), 2);
    assert_eq!(
        conditions.iter().map(|(id, _)| *id).collect::<Vec<_>>(),
        expected
    );
}

#[test]
fn loan_phase_repetition() {
    let measure = std::env::var_os("OMEGA_LOAN_BENCH").is_some();
    let workloads: &[usize] = if measure { &[8, 256] } else { &[8] };
    let worker_counts: &[usize] = if measure { &[1, 16] } else { &[1] };
    let repetitions = if measure { 3 } else { 1 };
    for &calls in workloads {
        let source = workload(calls, 128);
        let input = crate::test_pipeline::lower_entry_with_core(&source);
        let module = &input.module;
        let machine = module
            .machines
            .iter()
            .find(|body| body.blocks.len() > 1)
            .unwrap();
        assert!(!module.scalars.scalar_applications.declarations().is_empty());
        let captures =
            terminal_semantics::descriptor_results::TerminalScalarCaptures::new(module, machine)
                .unwrap();
        assert!(captures.writes.is_empty());
        let tables = input.tables.machines.get(machine.id).unwrap();
        let loans = tables
            .obligations
            .values()
            .filter(|row| {
                matches!(
                    row.kind,
                    terminal_check_tables::obligations::ObligationKind::Loan { .. }
                )
            })
            .count();
        assert_eq!(loans, 2 * calls + 1);
        eprintln!(
            "loans={loans} obligations={} calls={calls} machines={} blocks={} operations={} applications={}",
            tables.obligations.len(),
            module.machines.len(),
            machine.blocks.len(),
            machine.operations().count(),
            module.scalars.scalar_applications.declarations().len()
        );
        for &workers in worker_counts {
            let budget = ExecutionBudget::with_workers(workers).unwrap();
            let mut times = Vec::new();
            for _ in 0..repetitions {
                let sample = budget.run(|| {
                    let analyses = terminal_semantics::ModuleAnalyses::new(module).unwrap();
                    let start = Instant::now();
                    let conditions =
                        terminal_semantics::layout_call_conditions_in(&analyses, machine).unwrap();
                    let elapsed = start.elapsed();
                    assert!(conditions.is_empty());
                    let checked = input.clone();
                    let before = compile_work_counters();
                    let started = Instant::now();
                    let mut activity = crate::ProofSearchActivity::default();
                    let verdict = crate::verdict::judge_owing_with_activity(
                        Ok(checked),
                        crate::verdict::AppliedContracts::Undecided,
                        &mut activity,
                    )
                    .unwrap();
                    let after = compile_work_counters();
                    let kernel = after.kernel_verifications - before.kernel_verifications;
                    eprintln!(
                        "workers={workers} layout={elapsed:?} check={:?} solver={} kernel={kernel}",
                        started.elapsed(),
                        activity.started()
                    );
                    assert!(
                        matches!(verdict, crate::RouteVerdict::Accepted(_)),
                        "{verdict:?}"
                    );
                    elapsed
                });
                times.push(sample);
            }
            eprintln!(
                "workers={workers} min={:?} mean={:?} max={:?}",
                times.iter().min().unwrap(),
                times.iter().sum::<std::time::Duration>() / repetitions,
                times.iter().max().unwrap()
            );
        }
    }
}
