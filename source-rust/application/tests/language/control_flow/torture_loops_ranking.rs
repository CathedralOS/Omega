// Deterministic torture suite for state-machine loops, termination ranking,
// lexicographic measures, mutual-recursion cycles, early returns out of nested
// states, and state transfers carrying mutable views + aggregates.
//
// Every positive case asserts:
//   1. Psi interpreter (`omega run`) returns cleanly with exact
//      exit status 0 and empty stdout/stderr.
//   2. Native compilation with `--every-validator` (`omega build --every-validator`)
//      succeeds and the built native binary agrees with Psi on exit status,
//      stdout, and stderr.
//
// Every negative twin asserts:
//   1. Compile-time checking (`omega --check`) rejects the program (0 exit-0 escapes).
//   2. No panic or internal compiler error (0 ICEs).
//   3. The diagnostic matches the expected semantic failure family (never a typo
//      or accidental parse error).

#[allow(dead_code)]
#[path = "../../support/observations.rs"]
mod observations;
use observations::project;

use std::process::Command;

fn assert_positive_native_eq_psi_every_validator(case_name: &str, source: &str) {
    // 1. Psi interpreter run.
    let psi_scratch = project::stage(case_name, &[("main.omg", source)]);
    let (psi_output, psi_report) = observations::run(&psi_scratch, &["run"], &["main.omg"]);
    assert!(
        psi_output.status.success(),
        "[{case_name}] Psi run failed:\n{psi_report}"
    );
    let psi_stdout = psi_output.stdout;
    let psi_stderr = psi_output.stderr;
    assert!(
        psi_stdout.is_empty() && psi_stderr.is_empty(),
        "[{case_name}] expected silent Psi run, got stdout={psi_stdout:?} stderr={psi_stderr:?}"
    );

    // 2. Native build with --every-validator + native execution.
    let native_scratch = project::stage(case_name, &[("main.omg", source)]);
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .args(["build", "--every-validator", "main.omg"])
        .current_dir(native_scratch.path());
    let built = project::build_and_run_command(&mut command);
    assert!(
        built.compiler.status.success(),
        "[{case_name}] native build with --every-validator failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&built.compiler.stdout),
        String::from_utf8_lossy(&built.compiler.stderr),
    );
    let native_executable = built
        .execution
        .expect("native binary executed after successful build");
    assert!(
        native_executable.status.success(),
        "[{case_name}] native execution failed: {native_executable:?}"
    );
    assert_eq!(
        native_executable.stdout, psi_stdout,
        "[{case_name}] native stdout diverged from Psi"
    );
    assert_eq!(
        native_executable.stderr, psi_stderr,
        "[{case_name}] native stderr diverged from Psi"
    );
    assert!(
        built
            .report
            .lines()
            .any(|line| line == "process-exit-excluded"),
        "[{case_name}] unexpected build report:\n{}",
        built.report
    );
}

fn assert_negative_rejected_cleanly(case_name: &str, source: &str, expected_fragments: &[&str]) {
    // Use a neutral scratch prefix so the case name never accidentally satisfies
    // diagnostic fragment checks via file paths.
    let scratch = project::stage("neg-case", &[("main.omg", source)]);
    let (output, report) = observations::run(&scratch, &["--check"], &["main.omg"]);
    assert!(
        !output.status.success(),
        "[{case_name}] UNSOUND ESCAPE: negative twin unexpectedly passed --check!\n{report}"
    );

    let lower = report.to_ascii_lowercase();
    for forbidden in [
        "panicked at",
        "internal compiler error",
        "rust_backtrace",
        "entered unreachable code",
        "stack overflow",
        "no admitted logical file",
        "expected identifier",
        "expected `;`",
    ] {
        assert!(
            !lower.contains(forbidden),
            "[{case_name}] unexpected ICE or test-authoring error (`{forbidden}`):\n{report}"
        );
    }

    if !expected_fragments.is_empty() {
        let matched = expected_fragments
            .iter()
            .any(|fragment| lower.contains(&fragment.to_ascii_lowercase()));
        assert!(
            matched,
            "[{case_name}] diagnostic did not match any expected fragment {expected_fragments:?}:\n{report}"
        );
    }
}

// ============================================================================
// POSITIVE CASES (Native == Psi + --every-validator)
// ============================================================================

#[test]
fn positive_deeply_nested_scalar_countdown() {
    let source = r#"
machine outer_sum(outer_remaining: u64, accumulator: u64) -> u64
requires outer_remaining <= 5 && accumulator <= 1000
terminates by outer_remaining
ensures result >= accumulator
{
    transition outer_remaining == 0 {
        true -> accumulator,
        false -> outer_step(outer_remaining, accumulator)
    }

    machine outer_step(outer_left: u64, running: u64) -> u64
    requires outer_left > 0 && outer_left <= 5 && running <= 1000
    terminates by outer_left
    ensures result >= running
    {
        let middle_contribution: u64 = middle_sum(outer_left, 0u64);
        transition running <= 900 && middle_contribution <= 100 {
            true -> outer_sum(outer_left - 1, running + middle_contribution),
            false -> running
        }
    }

    machine middle_sum(middle_remaining: u64, middle_acc: u64) -> u64
    requires middle_remaining <= 5 && middle_acc <= 80
    terminates by middle_remaining
    ensures result <= 100
    {
        transition middle_remaining == 0 {
            true -> middle_acc,
            false -> middle_step(middle_remaining, middle_acc)
        }

        machine middle_step(middle_left: u64, middle_running: u64) -> u64
        requires middle_left > 0 && middle_left <= 5 && middle_running <= 80
        terminates by middle_left
        ensures result <= 100
        {
            let inner_contribution: u64 = inner_sum(middle_left, 0u64);
            transition middle_running <= 60 && inner_contribution <= 20 {
                true -> middle_sum(middle_left - 1, middle_running + inner_contribution),
                false -> middle_running
            }
        }

        machine inner_sum(inner_remaining: u64, inner_acc: u64) -> u64
        requires inner_remaining <= 5 && inner_acc <= 20
        terminates by inner_remaining
        ensures result <= 20
        {
            transition inner_remaining == 0 {
                true -> inner_acc,
                false -> inner_step(inner_remaining, inner_acc)
            }

            machine inner_step(inner_left: u64, inner_running: u64) -> u64
            requires inner_left > 0 && inner_left <= 5 && inner_running <= 20
            terminates by inner_left
            ensures result <= 20
            {
                transition inner_running <= 15 {
                    true -> inner_sum(inner_left - 1, inner_running + inner_left),
                    false -> inner_running
                }
            }
        }
    }
}

machine main() crashes? Trap {
    // inner_sum(k, 0) = k*(k+1)/2 for k<=5 (max 15):
    //   k=1 -> 1, k=2 -> 3, k=3 -> 6, k=4 -> 10, k=5 -> 15.
    // middle_sum(m, 0) = sum_{k=1..m} k*(k+1)/2:
    //   m=1 -> 1, m=2 -> 4, m=3 -> 10, m=4 -> 20, m=5 -> 35.
    // outer_sum(5, 0) = 1 + 4 + 10 + 20 + 35 = 70.
    let total: u64 = outer_sum(5u64, 0u64);
    transition total == 70u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_eq_psi_every_validator("torture_nested_scalar_countdown", source);
}

#[test]
fn positive_limit_minus_index_and_increasing_views() {
    let source = r#"
use {omega}/language/core/math/nat.omg;

machine sum_limit_minus_index(values: @[u64; 6], index: u64, limit: u64, running: u64) -> u64
requires limit <= 6 && index <= limit && running <= 1000
terminates by (limit - index)
{
    transition index == limit {
        true -> running,
        false -> advance(values, index, limit, running)
    }

    machine advance(items: @[u64; 6], cursor: u64, bound: u64, total: u64) -> u64
    requires bound <= 6 && cursor < bound && total <= 1000
    terminates by (bound - cursor)
    {
        let element: u64 = items[cursor];
        transition element <= 100 && total <= 900 {
            true -> sum_limit_minus_index(items, cursor + 1, bound, total + element),
            false -> total
        }
    }
}

machine sum_increasing_to(values: @[u64; 6], index: u64, running: u64) -> u64
requires index <= 6 && running <= 1000
terminates by index -> |nat|::Nat::IncreasingTo(6)
{
    transition index == 6 {
        true -> running,
        false -> step(values, index, running)
    }

    machine step(items: @[u64; 6], cursor: u64, total: u64) -> u64
    requires cursor < 6 && total <= 1000
    terminates by cursor -> |nat|::Nat::IncreasingTo(6)
    {
        let element: u64 = items[cursor];
        transition element <= 100 && total <= 900 {
            true -> sum_increasing_to(items, cursor + 1, total + element),
            false -> total
        }
    }
}

machine sum_bounded_distance(values: @[u64; 6], cursor: u64, limit: u64, running: u64) -> u64
requires limit <= 6 && cursor <= limit && running <= 1000
terminates by (cursor, limit) -> |nat|::Nat::BoundedDistance
{
    transition cursor == limit {
        true -> running,
        false -> step(values, cursor, limit, running)
    }

    machine step(items: @[u64; 6], position: u64, bound: u64, total: u64) -> u64
    requires bound <= 6 && position < bound && total <= 1000
    terminates by (position, bound) -> |nat|::Nat::BoundedDistance
    {
        let element: u64 = items[position];
        transition element <= 100 && total <= 900 {
            true -> sum_bounded_distance(items, position + 1, bound, total + element),
            false -> total
        }
    }
}

machine main() crashes? Trap {
    let data: [u64; 6] = [3u64, 7u64, 11u64, 13u64, 17u64, 19u64];
    let first: u64 = sum_limit_minus_index(@data, 0u64, 6u64, 0u64);
    let second: u64 = sum_increasing_to(@data, 0u64, 0u64);
    let third: u64 = sum_bounded_distance(@data, 0u64, 6u64, 0u64);
    // 3 + 7 + 11 + 13 + 17 + 19 = 70
    transition first == 70u64 && second == 70u64 && third == 70u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_eq_psi_every_validator("torture_limit_minus_index_views", source);
}

#[test]
fn positive_lexicographic_two_tuple_and_three_tuple() {
    let source = r#"
data GridProgress [copy] {
    outer: u64;
    inner: u64;
    canary: u64;
}

measure GridProgress::Order lexicographic { outer, inner }

machine walk_grid(visits: @mutable u64, progress: GridProgress)
requires progress.outer <= 4 && progress.inner <= 3
terminates by progress -> GridProgress::Order
{
    transition {
        _ -> dispatch(visits, progress)
    }

    machine dispatch(counter: @mutable u64, current: GridProgress)
    requires current.outer <= 4 && current.inner <= 3
    terminates by current -> GridProgress::Order
    {
        transition current.inner > 0 {
            true -> step_inner(counter, current),
            false -> step_outer(counter, current)
        }
    }

    machine step_inner(counter: @mutable u64, current: GridProgress)
    requires current.outer <= 4 && current.inner > 0 && current.inner <= 3
    terminates by current -> GridProgress::Order
    {
        transition $counter < 1000 {
            true -> step_inner_finish(counter, current),
            false -> {}
        }

        machine step_inner_finish(counter: @mutable u64, current: GridProgress)
    requires current.outer <= 4 && current.inner > 0 && current.inner <= 3
    terminates by current -> GridProgress::Order
            requires $counter < 1000 {
                $counter = $counter + 1;
                walk_grid(
                    counter,
                    GridProgress {
                        outer: current.outer,
                        inner: current.inner - 1,
                        canary: current.canary,
                    },
                )
            }
    }

    machine step_outer(counter: @mutable u64, current: GridProgress)
    requires current.outer <= 4 && current.inner == 0
    terminates by current -> GridProgress::Order
    {
        transition current.outer > 0 {
            true -> step_outer_finish(counter, current),
            false -> {}
        }

        machine step_outer_finish(counter: @mutable u64, current: GridProgress)
    requires current.outer <= 4 && current.inner == 0
    terminates by current -> GridProgress::Order
            requires current.outer > 0 {
                transition $counter < 1000 {
                    true -> step_outer_step_2(counter, current),
                    false -> {}
                }

                machine step_outer_step_2(counter: @mutable u64, current: GridProgress)
    requires current.outer <= 4 && current.inner == 0
    terminates by current -> GridProgress::Order
            requires current.outer > 0
                    requires $counter < 1000 {
                        $counter = $counter + 1;
                        walk_grid(
                            counter,
                            GridProgress {
                                outer: current.outer - 1,
                                inner: 3u64,
                                canary: current.canary,
                            },
                        )
                    }
            }
    }
}

data CubeProgress [copy] {
    high: u64;
    mid: u64;
    low: u64;
}

measure CubeProgress::Order lexicographic { high, mid, low }

machine walk_cube(visits: @mutable u64, cube: CubeProgress)
requires cube.high <= 2 && cube.mid <= 2 && cube.low <= 2
terminates by cube -> CubeProgress::Order
{
    transition cube.low > 0 {
        true -> dec_low(visits, cube),
        false -> check_mid(visits, cube)
    }

    machine dec_low(counter: @mutable u64, current: CubeProgress)
    requires current.high <= 2 && current.mid <= 2 && current.low > 0 && current.low <= 2
    terminates by current -> CubeProgress::Order
    {
        transition $counter < 1000 {
            true -> dec_low_finish(counter, current),
            false -> {}
        }

        machine dec_low_finish(counter: @mutable u64, current: CubeProgress)
    requires current.high <= 2 && current.mid <= 2 && current.low > 0 && current.low <= 2
    terminates by current -> CubeProgress::Order
            requires $counter < 1000 {
                $counter = $counter + 1;
                walk_cube(
                    counter,
                    CubeProgress {
                        high: current.high,
                        mid: current.mid,
                        low: current.low - 1,
                    },
                )
            }
    }

    machine check_mid(counter: @mutable u64, current: CubeProgress)
    requires current.high <= 2 && current.mid <= 2 && current.low == 0
    terminates by current -> CubeProgress::Order
    {
        transition current.mid > 0 {
            true -> check_mid_finish(counter, current),
            false -> check_high(counter, current)
        }

        machine check_mid_finish(counter: @mutable u64, current: CubeProgress)
    requires current.high <= 2 && current.mid <= 2 && current.low == 0
    terminates by current -> CubeProgress::Order
            requires current.mid > 0 {
                transition $counter < 1000 {
                    true -> check_mid_step_2(counter, current),
                    false -> {}
                }

                machine check_mid_step_2(counter: @mutable u64, current: CubeProgress)
    requires current.high <= 2 && current.mid <= 2 && current.low == 0
    terminates by current -> CubeProgress::Order
            requires current.mid > 0
                    requires $counter < 1000 {
                        $counter = $counter + 1;
                        walk_cube(
                            counter,
                            CubeProgress {
                                high: current.high,
                                mid: current.mid - 1,
                                low: 2u64,
                            },
                        )
                    }
            }
    }

    machine check_high(counter: @mutable u64, current: CubeProgress)
    requires current.high <= 2 && current.mid == 0 && current.low == 0
    terminates by current -> CubeProgress::Order
    {
        transition current.high > 0 {
            true -> check_high_finish(counter, current),
            false -> {}
        }

        machine check_high_finish(counter: @mutable u64, current: CubeProgress)
    requires current.high <= 2 && current.mid == 0 && current.low == 0
    terminates by current -> CubeProgress::Order
            requires current.high > 0 {
                transition $counter < 1000 {
                    true -> check_high_step_2(counter, current),
                    false -> {}
                }

                machine check_high_step_2(counter: @mutable u64, current: CubeProgress)
    requires current.high <= 2 && current.mid == 0 && current.low == 0
    terminates by current -> CubeProgress::Order
            requires current.high > 0
                    requires $counter < 1000 {
                        $counter = $counter + 1;
                        walk_cube(
                            counter,
                            CubeProgress {
                                high: current.high - 1,
                                mid: 2u64,
                                low: 2u64,
                            },
                        )
                    }
            }
    }
}

machine main() crashes? Trap {
    mutable grid_visits: u64 = 0u64;
    // Grid (outer=4, inner=3) -> 4*4 + 3 = 19 transitions to reach (0, 0).
    walk_grid(@mutable grid_visits, GridProgress { outer: 4u64, inner: 3u64, canary: 91u64 });

    mutable cube_visits: u64 = 0u64;
    // Cube (2, 2, 2) -> 3*3*3 - 1 = 26 transitions to reach (0, 0, 0).
    walk_cube(@mutable cube_visits, CubeProgress { high: 2u64, mid: 2u64, low: 2u64 });

    transition grid_visits == 19u64 && cube_visits == 26u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_eq_psi_every_validator("torture_lexicographic_2_and_3", source);
}

#[test]
fn strict_counterexample_allows_proved_nonincrease_only_with_cycle_descent() {
    // A zero skip preserves the count. Only the return transfer guarantees progress.
    let source = r#"
machine count(
    remaining: u64,
    skipped: u64
) -> u64
    terminates by remaining {
    transition remaining > skipped {
        true -> step(remaining - skipped),
        false -> remaining
    }

    machine step(
        remaining: u64
    ) -> u64
        requires remaining > 0
        terminates by remaining {
        count(remaining - 1, 0)
    }
}

public machine main()
    crashes? Trap {
    match count(3, 1) == 0 {
        true -> {},
        false -> {
            crash Trap;
        }
    };
}
"#;
    assert_positive_native_eq_psi_every_validator("optional_skip_then_decrement", source);

    let stalled = source.replace("count(remaining - 1, 0)", "count(remaining, 0)");
    assert_negative_rejected_cleanly(
        "optional_skip_without_decrement",
        &stalled,
        &["terminates by"],
    );
}

#[test]
fn positive_three_state_and_four_state_mutual_recursion_cycles() {
    let source = r#"
machine three_cycle(remaining: u64, checksum: u64) -> u64
requires remaining <= 12 && checksum <= 10000
terminates by remaining
{
    transition remaining == 0 {
        true -> checksum,
        false -> phase_a(remaining, checksum)
    }

    machine phase_a(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 12 && acc <= 10000
    terminates by rem
    {
        transition acc <= 9900 {
            true -> phase_b(rem, acc + 1),
            false -> acc
        }
    }

    machine phase_b(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 12 && acc <= 10000
    terminates by rem
    {
        // Shortcut directly back to three_cycle with strict decrease on even rem,
        // otherwise preserve rank into phase_c which strictly decreases.
        transition rem == 2 || rem == 4 || rem == 6 {
            true -> phase_b_finish(rem, acc),
            false -> phase_b_finish_2(rem, acc)
        }

        machine phase_b_finish(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 12 && acc <= 10000
    terminates by rem {
                transition acc <= 9900 {
                    true -> three_cycle(rem - 1, acc + 10),
                    false -> acc
                }
            }

        machine phase_b_finish_2(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 12 && acc <= 10000
    terminates by rem {
                transition acc <= 9900 {
                    true -> phase_c(rem, acc + 2),
                    false -> acc
                }
            }
    }

    machine phase_c(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 12 && acc <= 10000
    terminates by rem
    {
        transition acc <= 9900 {
            true -> three_cycle(rem - 1, acc + 3),
            false -> acc
        }
    }
}

machine four_cycle(remaining: u64, checksum: u64) -> u64
requires remaining <= 10 && checksum <= 10000
terminates by remaining
{
    transition remaining == 0 {
        true -> checksum,
        false -> stage_zero(remaining, checksum)
    }

    machine stage_zero(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 10 && acc <= 10000
    terminates by rem
    {
        transition acc <= 9900 {
            true -> stage_one(rem, acc + 1),
            false -> acc
        }
    }

    machine stage_one(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 10 && acc <= 10000
    terminates by rem
    {
        // Conditional rank-preserving skip to stage_three on rem == 5.
        transition rem == 5 {
            true -> stage_one_finish(rem, acc),
            false -> stage_one_finish_2(rem, acc)
        }

        machine stage_one_finish(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 10 && acc <= 10000
    terminates by rem
            requires rem == 5 {
                transition acc <= 9900 {
                    true -> stage_three(rem, acc + 20),
                    false -> acc
                }
            }

        machine stage_one_finish_2(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 10 && acc <= 10000
    terminates by rem
            requires rem != 5 {
                transition acc <= 9900 {
                    true -> stage_two(rem, acc + 2),
                    false -> acc
                }
            }
    }

    machine stage_two(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 10 && acc <= 10000
    terminates by rem
    {
        // Early strict-decrease shortcut to four_cycle on rem == 3.
        transition rem == 3 {
            true -> stage_two_finish(rem, acc),
            false -> stage_two_finish_2(rem, acc)
        }

        machine stage_two_finish(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 10 && acc <= 10000
    terminates by rem
            requires rem == 3 {
                transition acc <= 9900 {
                    true -> four_cycle(rem - 1, acc + 30),
                    false -> acc
                }
            }

        machine stage_two_finish_2(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 10 && acc <= 10000
    terminates by rem
            requires rem != 3 {
                transition acc <= 9900 {
                    true -> stage_three(rem, acc + 4),
                    false -> acc
                }
            }
    }

    machine stage_three(rem: u64, acc: u64) -> u64
    requires rem > 0 && rem <= 10 && acc <= 10000
    terminates by rem
    {
        transition acc <= 9900 {
            true -> four_cycle(rem - 1, acc + 8),
            false -> acc
        }
    }
}

machine main() crashes? Trap {
    // three_cycle(6, 0):
    //   rem=6: a(+1) -> b(+10, rem=5) = +11
    //   rem=5: a(+1) -> b(+2) -> c(+3, rem=4) = +6
    //   rem=4: a(+1) -> b(+10, rem=3) = +11
    //   rem=3: a(+1) -> b(+2) -> c(+3, rem=2) = +6
    //   rem=2: a(+1) -> b(+10, rem=1) = +11
    //   rem=1: a(+1) -> b(+2) -> c(+3, rem=0) = +6
    //   total = 3*11 + 3*6 = 51
    let three_result: u64 = three_cycle(6u64, 0u64);

    // four_cycle(6, 0):
    //   rem=6: 0(+1)->1(+2)->2(+4)->3(+8) = +15
    //   rem=5: 0(+1)->1(+20)->3(+8) = +29
    //   rem=4: +15
    //   rem=3: 0(+1)->1(+2)->2(+30) = +33
    //   rem=2: +15
    //   rem=1: +15
    //   total = 4*15 + 29 + 33 = 122
    let four_result: u64 = four_cycle(6u64, 0u64);

    transition three_result == 51u64 && four_result == 122u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_eq_psi_every_validator("torture_three_and_four_cycles", source);
}

#[test]
fn positive_early_return_out_of_nested_states() {
    let source = r#"
data SearchResult [copy] {
    found: bool8;
    index: u64;
    value: u64;
}

machine find_threshold(values: @[u64; 8], index: u64, threshold: u64) -> SearchResult
requires index <= 8
terminates by (8u64 - index)
ensures result.index <= 8
{
    transition index == 8 {
        true -> SearchResult { found: false, index: 8u64, value: 0u64 },
        false -> inspect_slot(values, index, threshold)
    }

    machine inspect_slot(items: @[u64; 8], cursor: u64, target: u64) -> SearchResult
    requires cursor < 8
    terminates by (8u64 - cursor)
    ensures result.index <= 8
    {
        let current: u64 = items[cursor];
        transition current >= target {
            true -> SearchResult { found: true, index: cursor, value: current },
            false -> inspect_double(items, cursor, target, current)
        }
    }

    machine inspect_double(items: @[u64; 8], cursor: u64, target: u64, current: u64) -> SearchResult
    requires cursor < 8
    terminates by (8u64 - cursor)
    ensures result.index <= 8
    {
        transition current <= 500 && current + current == target {
            true -> SearchResult { found: true, index: cursor, value: current + current },
            false -> find_threshold(items, cursor + 1, target)
        }
    }
}

machine main() crashes? Trap {
    let table: [u64; 8] = [4u64, 9u64, 15u64, 21u64, 30u64, 42u64, 55u64, 80u64];

    // Early return from inspect_slot at index 4 (value 30 >= 25).
    let hit_direct: SearchResult = find_threshold(@table, 0u64, 25u64);
    // Early return from inspect_double at index 1 (9 + 9 == 18).
    let hit_double: SearchResult = find_threshold(@table, 0u64, 18u64);
    // Exhaustion return (none >= 99 and none doubled == 99).
    let miss: SearchResult = find_threshold(@table, 0u64, 99u64);

    let ok_direct: bool8 = hit_direct.found && hit_direct.index == 4u64 && hit_direct.value == 30u64;
    let ok_double: bool8 = hit_double.found && hit_double.index == 1u64 && hit_double.value == 18u64;
    let ok_miss: bool8 = !miss.found && miss.index == 8u64 && miss.value == 0u64;

    transition ok_direct && ok_double && ok_miss {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_eq_psi_every_validator("torture_early_return_nested", source);
}

#[test]
fn positive_state_transfers_with_mutable_views_and_aggregates() {
    let source = r#"
data Counters [copy] {
    even_hits: u64;
    odd_hits: u64;
    canary: u64;
}

data Envelope [copy] {
    outer_tag: u64;
    counters: Counters;
}

data TransferRank [copy] {
    pass: u64;
    slot: u64;
}

measure TransferRank::Order lexicographic { pass, slot }

machine apply_passes(
    counters: @mutable Counters,
    buffer: @mutable [u64; 4],
    rank: TransferRank
)
requires rank.pass <= 2 && rank.slot <= 3
terminates by rank -> TransferRank::Order
{
    transition rank.slot > 0 {
        true -> mutate_slot(counters, buffer, rank),
        false -> finish_pass(counters, buffer, rank)
    }

    machine mutate_slot(
        target: @mutable Counters,
        slots: @mutable [u64; 4],
        current: TransferRank
    )
    requires current.pass <= 2 && current.slot > 0 && current.slot <= 3
    terminates by current -> TransferRank::Order
    {
        let idx: u64 = current.slot;
        let existing: u64 = slots[idx];
        transition existing <= 100 && target.even_hits <= 100 && target.odd_hits <= 100 {
            true -> mutate_slot_finish(target, slots, current, existing, idx),
            false -> {}
        }

        machine mutate_slot_finish(target: @mutable Counters, slots: @mutable [u64; 4], current: TransferRank, existing: u64, idx: u64)
    requires current.pass <= 2 && current.slot > 0 && current.slot <= 3
    terminates by current -> TransferRank::Order
            requires existing <= 100 && target.even_hits <= 100 && target.odd_hits <= 100 {
                slots[idx] = existing + current.pass + 1;
                transition idx == 2 {
                    true -> mutate_slot_step_2(target, slots, current, existing, idx),
                    false -> mutate_slot_step_3(target, slots, current, existing, idx)
                }

                machine mutate_slot_step_2(target: @mutable Counters, slots: @mutable [u64; 4], current: TransferRank, existing: u64, idx: u64)
    requires current.pass <= 2 && current.slot > 0 && current.slot <= 3
    terminates by current -> TransferRank::Order
            requires existing <= 100 && target.even_hits <= 100 && target.odd_hits <= 100
                    requires idx == 2 {
                        target.even_hits = target.even_hits + 1;
                        apply_passes(
                            target,
                            slots,
                            TransferRank { pass: current.pass, slot: current.slot - 1 }
                        )
                    }

                machine mutate_slot_step_3(target: @mutable Counters, slots: @mutable [u64; 4], current: TransferRank, existing: u64, idx: u64)
    requires current.pass <= 2 && current.slot > 0 && current.slot <= 3
    terminates by current -> TransferRank::Order
            requires existing <= 100 && target.even_hits <= 100 && target.odd_hits <= 100
                    requires idx != 2 {
                        target.odd_hits = target.odd_hits + 1;
                        apply_passes(
                            target,
                            slots,
                            TransferRank { pass: current.pass, slot: current.slot - 1 }
                        )
                    }
            }
    }

    machine finish_pass(
        target: @mutable Counters,
        slots: @mutable [u64; 4],
        current: TransferRank
    )
    requires current.pass <= 2 && current.slot == 0
    terminates by current -> TransferRank::Order
    {
        let zero_val: u64 = slots[0];
        transition zero_val <= 100 && target.even_hits <= 100 {
            true -> finish_pass_finish(target, slots, current, zero_val),
            false -> {}
        }

        machine finish_pass_finish(target: @mutable Counters, slots: @mutable [u64; 4], current: TransferRank, zero_val: u64)
    requires current.pass <= 2 && current.slot == 0
    terminates by current -> TransferRank::Order
            requires zero_val <= 100 && target.even_hits <= 100 {
                slots[0] = zero_val + 10;
                target.even_hits = target.even_hits + 1;
                transition current.pass > 0 {
                    true -> apply_passes(
                        target,
                        slots,
                        TransferRank { pass: current.pass - 1, slot: 3u64 }
                    ),
                    false -> {}
                }
            }
    }
}

machine main() crashes? Trap {
    mutable envelope: Envelope = Envelope {
        outer_tag: 777u64,
        counters: Counters { even_hits: 0u64, odd_hits: 0u64, canary: 555u64 }
    };
    mutable buffer: [u64; 4] = [1u64, 2u64, 3u64, 4u64];

    // Ranked callee on a projected @mutable subplace (@mutable envelope.counters).
    apply_passes(
        @mutable envelope.counters,
        @mutable buffer,
        TransferRank { pass: 2u64, slot: 3u64 }
    );

    // 3 passes (pass = 2, 1, 0):
    //   slot 0: 1 + 10*3 = 31 (3 even_hits)
    //   slot 1: 2 + (3 + 2 + 1) = 8 (3 odd_hits)
    //   slot 2: 3 + (3 + 2 + 1) = 9 (3 even_hits)
    //   slot 3: 4 + (3 + 2 + 1) = 10 (3 odd_hits)
    //   even_hits = 6, odd_hits = 6, canary = 555, outer_tag = 777.
    let ok_buf: bool8 = buffer[0] == 31u64 && buffer[1] == 8u64 && buffer[2] == 9u64 && buffer[3] == 10u64;
    let ok_counts: bool8 = envelope.counters.even_hits == 6u64
        && envelope.counters.odd_hits == 6u64
        && envelope.counters.canary == 555u64
        && envelope.outer_tag == 777u64;

    transition ok_buf && ok_counts {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_eq_psi_every_validator("torture_mutable_views_aggregates", source);
}

#[test]
fn positive_signed_rank_crossing_zero_across_mutual_states() {
    let source = r#"
machine identity_signed(value: i64) -> i64
requires value >= -4i64 && value <= 4i64
ensures result == value
{
    value
}

measure SignedSpan::Rank(value: i64) -> i64 { identity_signed(value) }

machine descend_signed(level: i64, visits: @mutable u64)
requires level >= -4i64 && level <= 4i64
terminates by level -> SignedSpan::Rank in -4..=4
{
    transition level > -4i64 {
        true -> relay(level, visits),
        false -> {}
    }

    machine relay(current: i64, counter: @mutable u64)
    requires current > -4i64 && current <= 4i64
    terminates by current -> SignedSpan::Rank in -4..=4
    {
        transition $counter < 100 {
            true -> relay_finish(current, counter),
            false -> {}
        }

        machine relay_finish(current: i64, counter: @mutable u64)
    requires current > -4i64 && current <= 4i64
    terminates by current -> SignedSpan::Rank in -4..=4
            requires $counter < 100 {
                $counter = $counter + 1;
                descend_signed(current - 1i64, counter)
            }
    }
}

machine main() crashes? Trap {
    mutable visits: u64 = 0u64;
    // 4 -> 3 -> 2 -> 1 -> 0 -> -1 -> -2 -> -3 -> -4 : 8 steps
    descend_signed(4i64, @mutable visits);
    transition visits == 8u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_eq_psi_every_validator("torture_signed_rank_crossing_zero", source);
}

// ============================================================================
// NEGATIVE TWINS (MUST BE SOUNDLY REJECTED: 0 exit-0 escapes, 0 ICEs)
// ============================================================================

#[test]
fn negative_off_by_one_scalar_non_decreasing() {
    let source = r#"
machine bad_countdown(remaining: u64) -> u64
requires remaining <= 10
terminates by remaining
{
    transition remaining == 0 {
        true -> 0u64,
        false -> step(remaining)
    }

    machine step(rem: u64) -> u64
    requires rem > 0 && rem <= 10
    terminates by rem
    {
        // Off-by-one bug: passes `rem` instead of `rem - 1`.
        bad_countdown(rem)
    }
}

machine main() {
    let _: u64 = bad_countdown(5u64);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_off_by_one_scalar",
        source,
        &["terminates by", "decrease", "rank", "cycle"],
    );
}

#[test]
fn negative_off_by_one_limit_minus_index_non_decreasing() {
    let source = r#"
machine bad_ascend(index: u64, limit: u64) -> u64
requires limit <= 10 && index <= limit
terminates by (limit - index)
{
    transition index == limit {
        true -> index,
        false -> bad_ascend(index, limit)
    }
}

machine main() {
    let _: u64 = bad_ascend(0u64, 5u64);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_off_by_one_limit_minus_idx",
        source,
        &["terminates by", "decrease", "rank", "cycle"],
    );
}

#[test]
fn negative_lexicographic_equal_components() {
    let source = r#"
data Progress [copy] { outer: u64; inner: u64; }
measure Progress::Order lexicographic { outer, inner }

machine stuck_lex(progress: Progress) -> u64
requires progress.outer <= 3 && progress.inner <= 3
terminates by progress -> Progress::Order
{
    transition progress.inner > 0 {
        true -> stuck_lex(Progress { outer: progress.outer, inner: progress.inner }),
        false -> 0u64
    }
}

machine main() {
    let _: u64 = stuck_lex(Progress { outer: 2u64, inner: 2u64 });
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_lex_equal",
        source,
        &["terminates by", "decrease", "rank", "lexicographic"],
    );
}

#[test]
fn negative_lexicographic_outer_increases_while_inner_decreases() {
    let source = r#"
data Progress [copy] { outer: u64; inner: u64; }
measure Progress::Order lexicographic { outer, inner }

machine bad_lex_direction(progress: Progress) -> u64
requires progress.outer <= 3 && progress.inner <= 3
terminates by progress -> Progress::Order
{
    transition progress.inner > 0 && progress.outer < 3 {
        true -> bad_lex_direction(Progress { outer: progress.outer + 1, inner: progress.inner - 1 }),
        false -> 0u64
    }
}

machine main() {
    let _: u64 = bad_lex_direction(Progress { outer: 1u64, inner: 2u64 });
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_lex_wrong_direction",
        source,
        &["terminates by", "decrease", "rank", "lexicographic"],
    );
}

#[test]
fn negative_lexicographic_inner_resets_without_outer_decrease() {
    let source = r#"
data Progress [copy] { outer: u64; inner: u64; }
measure Progress::Order lexicographic { outer, inner }

machine bad_lex_reset(progress: Progress) -> u64
requires progress.outer <= 3 && progress.inner <= 3
terminates by progress -> Progress::Order
{
    transition progress.outer > 0 {
        true -> bad_lex_reset(Progress { outer: progress.outer, inner: 3u64 }),
        false -> 0u64
    }
}

machine main() {
    let _: u64 = bad_lex_reset(Progress { outer: 2u64, inner: 0u64 });
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_lex_bad_reset",
        source,
        &["terminates by", "decrease", "rank", "lexicographic"],
    );
}

#[test]
fn negative_hidden_three_state_mutual_cycle_without_rank() {
    let source = r#"
machine unranked_cycle(remaining: u64) -> u64
requires remaining <= 10
{
    transition remaining == 0 {
        true -> 0u64,
        false -> alpha(remaining)
    }

    machine alpha(rem: u64) -> u64
    requires rem > 0 && rem <= 10
    {
        beta(rem)
    }

    machine beta(rem: u64) -> u64
    requires rem > 0 && rem <= 10
    {
        gamma(rem)
    }

    machine gamma(rem: u64) -> u64
    requires rem > 0 && rem <= 10
    {
        unranked_cycle(rem - 1)
    }
}

machine main() {
    let _: u64 = unranked_cycle(5u64);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_hidden_unranked_3cycle",
        source,
        &["terminates", "cycle", "rank", "recursive"],
    );
}

#[test]
fn negative_four_state_hidden_rank_preserving_subcycle() {
    let source = r#"
machine four_with_bad_subcycle(remaining: u64, flag: bool8) -> u64
requires remaining <= 10
terminates by remaining
{
    transition remaining == 0 {
        true -> 0u64,
        false -> stage_zero(remaining, flag)
    }

    machine stage_zero(rem: u64, mode: bool8) -> u64
    requires rem > 0 && rem <= 10
    terminates by rem
    {
        stage_one(rem, mode)
    }

    machine stage_one(rem: u64, mode: bool8) -> u64
    requires rem > 0 && rem <= 10
    terminates by rem
    {
        stage_two(rem, mode)
    }

    machine stage_two(rem: u64, mode: bool8) -> u64
    requires rem > 0 && rem <= 10
    terminates by rem
    {
        // Hidden rank-preserving subcycle: stage_two -> stage_one -> stage_two!
        transition mode {
            true -> stage_one(rem, false),
            false -> stage_three(rem, false)
        }
    }

    machine stage_three(rem: u64, mode: bool8) -> u64
    requires rem > 0 && rem <= 10
    terminates by rem
    {
        four_with_bad_subcycle(rem - 1, mode)
    }
}

machine main() {
    let _: u64 = four_with_bad_subcycle(5u64, true);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_4state_hidden_subcycle",
        source,
        &["terminates by", "decrease", "cycle", "rank"],
    );
}

#[test]
fn negative_unsigned_rank_underflow_attempt() {
    let source = r#"
machine underflow_step(remaining: u64) -> u64
requires remaining <= 10
terminates by remaining
{
    // Missing guard `remaining > 0`: `remaining - 1` can underflow u64!
    underflow_step(remaining - 1)
}

machine main() {
    let _: u64 = underflow_step(5u64);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_unsigned_underflow",
        source,
        &[
            "underflow",
            "overflow",
            "subtract",
            "bound",
            "range",
            "prove",
        ],
    );
}

#[test]
fn negative_computed_subject_limit_minus_index_underflow() {
    let source = r#"
machine unguarded_distance(index: u64, limit: u64) -> u64
requires limit <= 10 && index <= 20
terminates by (limit - index)
{
    transition index >= limit {
        true -> 0u64,
        false -> unguarded_distance(index + 1, limit)
    }
}

machine main() {
    let _: u64 = unguarded_distance(0u64, 5u64);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_computed_subject_underflow",
        source,
        &[
            "underflow",
            "overflow",
            "subtract",
            "terminates by",
            "bound",
            "prove",
        ],
    );
}

#[test]
fn negative_signed_rank_below_declared_floor() {
    let source = r#"
machine identity_signed(value: i64) -> i64
requires value >= -10i64 && value <= 10i64
ensures result == value
{
    value
}

measure SignedFloor::Rank(value: i64) -> i64 { identity_signed(value) }

machine breach_floor(level: i64) -> i64
requires level >= -2i64 && level <= 5i64
terminates by level -> SignedFloor::Rank in 0..=5
{
    transition level > -2i64 {
        true -> breach_floor(level - 1i64),
        false -> level
    }
}

machine main() {
    let _: i64 = breach_floor(3i64);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_signed_below_floor",
        source,
        &[
            "terminates by",
            "floor",
            "range",
            "bound",
            "in ",
            "rank",
            "prove",
        ],
    );
}

#[test]
fn negative_increasing_to_moving_bound() {
    let source = r#"
use {omega}/language/core/math/nat.omg;

machine moving_ceiling(index: u64, limit: u64) -> u64
requires index <= limit && limit <= 10
terminates by index -> |nat|::Nat::IncreasingTo(limit)
{
    transition index == limit {
        true -> index,
        false -> moving_ceiling_advance(index, limit)
    }

    machine moving_ceiling_advance(index: u64, limit: u64) -> u64
requires index <= limit && limit <= 10
terminates by index -> |nat|::Nat::IncreasingTo(limit)
        requires index != limit {
            transition limit < 10 {
                true -> moving_ceiling(index + 1, limit + 1),
                false -> index
            }
        }
}

machine main() {
    let _: u64 = moving_ceiling(0u64, 5u64);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_moving_increasing_to_bound",
        source,
        &[
            "terminates by",
            "bound",
            "increasingto",
            "decrease",
            "preserve",
            "rank",
        ],
    );
}

#[test]
fn negative_mutable_view_rank_corruption() {
    let source = r#"
data Countdown {
    remaining: u64;
}

machine corrupt_rank(state: @mutable Countdown) -> u64
requires state.remaining <= 10
terminates by state.remaining
{
    transition state.remaining == 0 {
        true -> 0u64,
        false -> corrupt_rank_advance(state)
    }

    machine corrupt_rank_advance(state: @mutable Countdown) -> u64
requires state.remaining <= 10
terminates by state.remaining
        requires state.remaining != 0 {
            // Corrupts the rank field to stay unchanged instead of decreasing.
            state.remaining = state.remaining;
            corrupt_rank(state)
        }
}

machine main() {
    mutable state: Countdown = Countdown { remaining: 5u64 };
    let _: u64 = corrupt_rank(@mutable state);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_mutable_rank_corruption",
        source,
        &["terminates by", "decrease", "rank", "cycle"],
    );
}

// ============================================================================
// WAVE 2 ADVERSARIAL CASES: QUALIFIED MEASURES, MULTI-VIEW SCC, SLICES,
// MULTI-STEP DESCENT, OVERFLOW SUBJECTS, NON-TAIL & TERMINATES? SOUNDNESS
// ============================================================================

#[test]
fn positive_same_leaf_qualified_computed_measures_resolve_independently() {
    // Regression test for full-path user measure resolution: Alpha::Score and
    // Beta::Score share the leaf name `Score` but define opposite directions.
    let source = r#"
machine alpha_rank(value: u64) -> u64
requires value <= 10
ensures result == value
{
    value
}

machine beta_rank(value: u64) -> u64
requires value <= 10
ensures result == 10u64 - value
{
    10u64 - value
}

measure Alpha::Score(value: u64) -> u64 { alpha_rank(value) }
measure Beta::Score(value: u64) -> u64 { beta_rank(value) }

machine descend_alpha(cursor: u64, acc: u64) -> u64
requires cursor <= 10 && acc <= 1000
terminates by cursor -> Alpha::Score in 0..=10
{
    transition cursor == 0 {
        true -> acc,
        false -> descend_alpha_advance(cursor, acc)
    }

    machine descend_alpha_advance(cursor: u64, acc: u64) -> u64
requires cursor <= 10 && acc <= 1000
terminates by cursor -> Alpha::Score in 0..=10
        requires cursor != 0 {
            transition acc <= 900 {
                true -> descend_alpha(cursor - 1, acc + cursor),
                false -> acc
            }
        }
}

machine ascend_beta(cursor: u64, acc: u64) -> u64
requires cursor <= 10 && acc <= 1000
terminates by cursor -> Beta::Score in 0..=10
{
    transition cursor == 10 {
        true -> acc,
        false -> ascend_beta_advance(cursor, acc)
    }

    machine ascend_beta_advance(cursor: u64, acc: u64) -> u64
requires cursor <= 10 && acc <= 1000
terminates by cursor -> Beta::Score in 0..=10
        requires cursor != 10 {
            transition acc <= 900 {
                true -> ascend_beta(cursor + 1, acc + cursor),
                false -> acc
            }
        }
}

machine main() crashes? Trap {
    // descend_alpha(5, 0) = 5 + 4 + 3 + 2 + 1 = 15
    let alpha_sum: u64 = descend_alpha(5u64, 0u64);
    // ascend_beta(5, 0) = 5 + 6 + 7 + 8 + 9 = 35
    let beta_sum: u64 = ascend_beta(5u64, 0u64);
    transition alpha_sum == 15u64 && beta_sum == 35u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_eq_psi_every_validator("torture_same_leaf_computed_measures", source);
}

#[test]
fn positive_mutual_scc_with_mixed_scalar_and_distance_ranks() {
    // Spec: mutually recursive members may map their inputs into the joint
    // ranking via different expressions (scalar countdown vs `limit - cursor`).
    let source = r#"
machine countdown_side(remaining: u64, limit: u64, acc: u64) -> u64
requires limit <= 10 && remaining <= limit && acc <= 1000
terminates by remaining
{
    transition remaining == 0 {
        true -> acc,
        false -> countdown_side_finish(remaining, limit, acc)
    }

    machine countdown_side_finish(remaining: u64, limit: u64, acc: u64) -> u64
requires limit <= 10 && remaining <= limit && acc <= 1000
terminates by remaining
        requires remaining != 0 {
            let cursor: u64 = limit - remaining;
            transition acc <= 900 {
                true -> distance_side(cursor, limit, acc + 1),
                false -> acc
            }
        }

    machine distance_side(cursor: u64, bound: u64, total: u64) -> u64
    requires bound <= 10 && cursor < bound && total <= 1000
    terminates by (bound - cursor)
    {
        let next_cursor: u64 = cursor + 1;
        let next_remaining: u64 = bound - next_cursor;
        transition total <= 900 {
            true -> countdown_side(next_remaining, bound, total + next_cursor),
            false -> total
        }
    }
}

machine main() crashes? Trap {
    // limit=5, remaining=5..1:
    //   step 1: acc+1, next_cursor=1 -> +1+1 = +2
    //   step 2: +1+2 = +3
    //   step 3: +1+3 = +4
    //   step 4: +1+4 = +5
    //   step 5: +1+5 = +6
    //   total = 2+3+4+5+6 = 20
    let result: u64 = countdown_side(5u64, 5u64, 0u64);
    transition result == 20u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_eq_psi_every_validator("torture_mixed_scc_ranks", source);
}

#[test]
fn positive_four_state_lexicographic_mutable_slice_and_early_aggregate_return() {
    // Combined pain test: 4-state cycle + 3-tuple lexicographic measure +
    // @mutable [u64] slice view + early 3-field aggregate (sret) return.
    let source = r#"
data ScanCube [copy] {
    layer: u64;
    row: u64;
    col: u64;
}

measure ScanCube::Order lexicographic { layer, row, col }

data ScanOutcome [copy] {
    stopped_early: bool8;
    writes: u64;
    checksum: u64;
}

machine scan_four_states(
    cells: @mutable [u64],
    cube: ScanCube,
    stop_at_writes: u64,
    writes: u64,
    checksum: u64
) -> ScanOutcome
requires cells.length == 4 && cube.layer <= 1 && cube.row <= 1 && cube.col <= 3 && writes <= 100 && checksum <= 10000
terminates by cube -> ScanCube::Order
{
    transition {
        _ -> stage_check(cells, cube, stop_at_writes, writes, checksum)
    }

    machine stage_check(
        buf: @mutable [u64],
        pos: ScanCube,
        limit_writes: u64,
        done_writes: u64,
        acc: u64
    ) -> ScanOutcome
    requires buf.length == 4 && pos.layer <= 1 && pos.row <= 1 && pos.col <= 3 && done_writes <= 100 && acc <= 10000
    terminates by pos -> ScanCube::Order
    {
        transition done_writes == limit_writes {
            true -> ScanOutcome { stopped_early: true, writes: done_writes, checksum: acc },
            false -> stage_mutate(buf, pos, limit_writes, done_writes, acc)
        }
    }

    machine stage_mutate(
        buf: @mutable [u64],
        pos: ScanCube,
        limit_writes: u64,
        done_writes: u64,
        acc: u64
    ) -> ScanOutcome
    requires buf.length == 4 && pos.layer <= 1 && pos.row <= 1 && pos.col <= 3 && done_writes <= 100 && acc <= 10000
    terminates by pos -> ScanCube::Order
    {
        let current: u64 = buf[pos.col];
        transition current <= 100 && done_writes < 100 && acc <= 9000 {
            true -> stage_mutate_finish(buf, pos, limit_writes, done_writes, acc, current),
            false -> ScanOutcome { stopped_early: false, writes: done_writes, checksum: acc }
        }

        machine stage_mutate_finish(buf: @mutable [u64], pos: ScanCube, limit_writes: u64, done_writes: u64, acc: u64, current: u64) -> ScanOutcome
    requires buf.length == 4 && pos.layer <= 1 && pos.row <= 1 && pos.col <= 3 && done_writes <= 100 && acc <= 10000
    terminates by pos -> ScanCube::Order
            requires current <= 100 && done_writes < 100 && acc <= 9000 {
                let updated: u64 = current + pos.layer + pos.row + 1;
                buf[pos.col] = updated;
                stage_advance(buf, pos, limit_writes, done_writes + 1, acc + updated)
            }
    }

    machine stage_advance(
        buf: @mutable [u64],
        pos: ScanCube,
        limit_writes: u64,
        done_writes: u64,
        acc: u64
    ) -> ScanOutcome
    requires buf.length == 4 && pos.layer <= 1 && pos.row <= 1 && pos.col <= 3 && done_writes <= 100 && acc <= 10000
    terminates by pos -> ScanCube::Order
    {
        transition pos.col > 0 {
            true -> scan_four_states(
                buf,
                ScanCube { layer: pos.layer, row: pos.row, col: pos.col - 1 },
                limit_writes,
                done_writes,
                acc
            ),
            false -> stage_step_2(buf, pos, limit_writes, done_writes, acc)
        }

        machine stage_step_2(buf: @mutable [u64], pos: ScanCube, limit_writes: u64, done_writes: u64, acc: u64) -> ScanOutcome
    requires buf.length == 4 && pos.layer <= 1 && pos.row <= 1 && pos.col <= 3 && done_writes <= 100 && acc <= 10000
    terminates by pos -> ScanCube::Order
            requires pos.col <= 0 {
                transition pos.row > 0 {
                    true -> scan_four_states(
                        buf,
                        ScanCube { layer: pos.layer, row: pos.row - 1, col: 3u64 },
                        limit_writes,
                        done_writes,
                        acc
                    ),
                    false -> stage_step_3(buf, pos, limit_writes, done_writes, acc)
                }

                machine stage_step_3(buf: @mutable [u64], pos: ScanCube, limit_writes: u64, done_writes: u64, acc: u64) -> ScanOutcome
    requires buf.length == 4 && pos.layer <= 1 && pos.row <= 1 && pos.col <= 3 && done_writes <= 100 && acc <= 10000
    terminates by pos -> ScanCube::Order
            requires pos.col <= 0
                    requires pos.row <= 0 {
                        transition pos.layer > 0 {
                            true -> scan_four_states(
                                buf,
                                ScanCube { layer: pos.layer - 1, row: 1u64, col: 3u64 },
                                limit_writes,
                                done_writes,
                                acc
                            ),
                            false -> ScanOutcome { stopped_early: false, writes: done_writes, checksum: acc }
                        }
                    }
            }
    }
}

machine main() crashes? Trap {
    mutable full_buf: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    // Full traversal of (1,1,3)..(0,0,0) visits 2*2*4 = 16 states.
    // Each cell gets incremented by (layer+row+1) across (1,1)->3, (1,0)->2, (0,1)->2, (0,0)->1 = 8 per cell.
    // Checksum per cell = 3 + 5 + 7 + 8 = 23; across 4 cells = 92.
    let full_res: ScanOutcome = scan_four_states(
        @mutable full_buf[..],
        ScanCube { layer: 1u64, row: 1u64, col: 3u64 },
        99u64,
        0u64,
        0u64
    );

    mutable early_buf: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    // Stop early after 5 writes:
    //   (1,1,3)->+3=3, (1,1,2)->+3=3, (1,1,1)->+3=3, (1,1,0)->+3=3, (1,0,3)->3+2=5.
    //   checksum = 3+3+3+3+5 = 17.
    let early_res: ScanOutcome = scan_four_states(
        @mutable early_buf[..],
        ScanCube { layer: 1u64, row: 1u64, col: 3u64 },
        5u64,
        0u64,
        0u64
    );

    let ok_full: bool8 = !full_res.stopped_early
        && full_res.writes == 16u64
        && full_res.checksum == 92u64
        && full_buf[0] == 8u64
        && full_buf[3] == 8u64;
    let ok_early: bool8 = early_res.stopped_early
        && early_res.writes == 5u64
        && early_res.checksum == 17u64
        && early_buf[3] == 5u64
        && early_buf[2] == 3u64;

    transition ok_full && ok_early {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_eq_psi_every_validator("torture_4state_lex_slice_sret", source);
}

#[test]
fn positive_multi_step_descent_and_offset_computed_subject() {
    // Tests computed subject `OFFSET + remaining` (proved safe by entry bound)
    // and multi-step descent (decrement by 1, decrement by 2, or early return).
    let source = r#"
const OFFSET: u64 = 7u64;

machine multi_step(remaining: u64, acc: u64) -> u64
requires remaining <= 20 && acc <= 1000
terminates by (OFFSET + remaining)
{
    transition remaining {
        0u64 -> acc,
        1u64 -> multi_step_advance(remaining, acc),
        3u64 -> acc + 100,
        _ -> multi_step_advance_4(remaining, acc)
    }

    machine multi_step_advance(remaining: u64, acc: u64) -> u64
requires remaining <= 20 && acc <= 1000
terminates by (OFFSET + remaining) {
            transition acc <= 900 {
                true -> multi_step(remaining - 1, acc + 10),
                false -> acc
            }
        }

    machine multi_step_advance_4(remaining: u64, acc: u64) -> u64
requires remaining <= 20 && acc <= 1000
terminates by (OFFSET + remaining) {
            transition remaining >= 2 && acc <= 900 {
                true -> multi_step(remaining - 2, acc + remaining),
                false -> acc
            }
        }
}

machine main() crashes? Trap {
    // Start at 9 (odd): 9 -> 7 (+9) -> 5 (+7) -> 3 (+5) -> early return +100 => 121.
    let odd_path: u64 = multi_step(9u64, 0u64);
    // Start at 6 (even): 6 -> 4 (+6) -> 2 (+4) -> 0 (+2) => 12.
    let even_path: u64 = multi_step(6u64, 0u64);
    transition odd_path == 121u64 && even_path == 12u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_eq_psi_every_validator("torture_multi_step_offset_rank", source);
}

#[test]
fn negative_computed_subject_addition_overflow_unguarded() {
    // Spec: `OFFSET + remaining` is valid only if entry facts prove no overflow;
    // a guard later in the body cannot supply that entry fact.
    let source = r#"
const OFFSET: u64 = 3u64;

machine overflow_subject(remaining: u64) -> u64
terminates by (OFFSET + remaining)
{
    transition remaining == 0 {
        true -> 0u64,
        false -> overflow_subject_advance(remaining)
    }

    machine overflow_subject_advance(remaining: u64) -> u64
terminates by (OFFSET + remaining)
        requires remaining != 0 {
            transition remaining <= 10 {
                true -> overflow_subject(remaining - 1),
                false -> 0u64
            }
        }
}

machine main() {
    let _: u64 = overflow_subject(5u64);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_subject_add_overflow",
        source,
        &[
            "overflow",
            "bound",
            "range",
            "prove",
            "terminates by",
            "add",
        ],
    );
}

#[test]
fn negative_non_tail_ranked_recursion_in_runtime_machine() {
    // Spec: ranked non-tail recursion is rejected for runtime lowering.
    let source = r#"
machine non_tail_sum(n: u64) -> u64
requires n <= 5
terminates by n
ensures result <= 100
{
    transition n == 0 {
        true -> 0u64,
        false -> non_tail_sum_advance(n)
    }

    machine non_tail_sum_advance(n: u64) -> u64
requires n <= 5
terminates by n
ensures result <= 100
        requires n != 0 {
            let sub: u64 = non_tail_sum(n - 1);
            transition sub <= 90 {
                true -> sub + n,
                false -> 90u64
            }
        }
}

machine main() {
    let _: u64 = non_tail_sum(4u64);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_non_tail_recursion",
        source,
        &["tail", "recurs", "cycle", "runtime", "stack"],
    );
}

#[test]
fn negative_combining_terminates_opt_out_and_terminates_by() {
    // Spec: the compiler rejects combining `terminates?` and `terminates by` on
    // the same machine.
    let source = r#"
machine conflicting_clauses(n: u64) -> u64
terminates?
terminates by n
{
    transition n == 0 {
        true -> 0u64,
        false -> conflicting_clauses(n - 1)
    }
}

machine main() {
    let _: u64 = conflicting_clauses(3u64);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_conflicting_terminates_clauses",
        source,
        &[
            "terminates?",
            "terminates by",
            "both",
            "duplicate",
            "conflict",
        ],
    );
}

#[test]
fn negative_terminating_loop_calling_non_terminating_callee() {
    // Spec: a terminating machine cannot call a `terminates?` callee.
    let source = r#"
machine maybe_forever(x: u64) -> u64
terminates?
{
    transition x == 0 {
        true -> 0u64,
        false -> maybe_forever(x)
    }
}

machine ranked_caller(remaining: u64) -> u64
requires remaining <= 5
terminates by remaining
{
    transition remaining == 0 {
        true -> maybe_forever(0u64),
        false -> ranked_caller(remaining - 1)
    }
}

machine main() {
    let _: u64 = ranked_caller(3u64);
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_calling_terminates_opt_out",
        source,
        &["terminates?", "terminat", "progress"],
    );
}

#[test]
fn negative_lexicographic_three_tuple_mid_increases_when_low_decreases() {
    let source = r#"
data Triple [copy] { high: u64; mid: u64; low: u64; }
measure Triple::Order lexicographic { high, mid, low }

machine bad_triple(t: Triple) -> u64
requires t.high <= 2 && t.mid <= 2 && t.low <= 2
terminates by t -> Triple::Order
{
    transition t.low > 0 && t.mid < 2 {
        true -> bad_triple(Triple { high: t.high, mid: t.mid + 1, low: t.low - 1 }),
        false -> 0u64
    }
}

machine main() {
    let _: u64 = bad_triple(Triple { high: 1u64, mid: 1u64, low: 1u64 });
}
"#;
    assert_negative_rejected_cleanly(
        "torture_neg_3tuple_mid_increases",
        source,
        &["terminates by", "decrease", "rank", "lexicographic"],
    );
}
