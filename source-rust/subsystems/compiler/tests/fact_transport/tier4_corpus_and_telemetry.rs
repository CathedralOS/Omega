//! Tier 4 (`tier4_*`): Real-world corpus workloads (`floor`, `generics_heavy`,
//! `codegen_heavy`), `M8` zero-default-overhead & isolated telemetry measurement,
//! native fact-transport closure gate (live `RetainedStageInputs` + `FactTransportAccounting`),
//! and Rust vs Omega self-host differential transport parity.
// Support test module for `fact_transport`: runs corpus seal/tamper checks,
// isolated M8 overhead telemetry, native range-transport probes, and self-host parity.

use crate::harness::{
    FactTransportReportRow, FactTransportTelemetryRow, ProjectBuildBundle, RetainedNativeAuditBody,
    compile_project_to_psi_and_native, compile_project_to_psi_only,
    emit_retained_native_body_for_audit, fixtures_root, flip_bit_in_psioevd, is_strict_mode,
    machine_has_name, read_proc_self_vm_hwm_kib, repo_root, run_psi_artifact, truncate_psioevd,
    try_compile_project_to_psi_and_native,
};
use compiler::stage_validators::{StageValidationResult, StageValidator, StageValidatorRequest};
use optimization_core::OptimizationSelections;
use std::process::{Command, Stdio};
use target::TargetProfile;
use terminal_codec::{
    CanonicalTerminalArtifact, CanonicalTerminalArtifactError, CodecError,
    EvidenceSealValidationError, EvidenceSealValidator,
};

fn verify_corpus_workload_seals_and_tamper(workload_name: &str) {
    let manifest = repo_root()
        .join("tools/bench/workloads")
        .join(workload_name)
        .join("build.omg");
    let (psi_artifact, psi_bytes) = compile_project_to_psi_only(&manifest);

    let evidence = psi_artifact
        .published_evidence()
        .unwrap_or_else(|| panic!("workload `{workload_name}` must emit PSIOEVD companion seals"));
    let seal_count = evidence.seals.len();
    assert!(
        seal_count > 0,
        "workload `{workload_name}` emitted 0 PSIOEVD seals"
    );

    EvidenceSealValidator::validate_all_seals(
        psi_artifact.semantic_module(),
        &evidence.seals,
        false,
    )
    .unwrap_or_else(|error| {
        panic!("workload `{workload_name}` seals failed independent validation: {error:?}")
    });

    // MUT-6 tamper controls on real corpus artifact bytes with exact error-variant checks:
    let flipped = flip_bit_in_psioevd(&psi_bytes, 0);
    let flipped_error = CanonicalTerminalArtifact::from_bytes(&flipped)
        .expect_err("workload accepted bit-flipped PSIOEVD seal");
    assert!(
        matches!(
            flipped_error,
            CanonicalTerminalArtifactError::Semantic(
                CodecError::NonCanonicalEncoding
                    | CodecError::UnexpectedEnd
                    | CodecError::MalformedMathematicalProofEvidence(
                        "operation evidence seal fingerprint mismatch"
                    )
            )
        ),
        "workload `{workload_name}` unexpected error on bit-flipped seal: {flipped_error:?}"
    );
    let mut tampered_seals = evidence.seals.clone();
    let tampered = tampered_seals.make_mut().last_mut().unwrap();
    let expected_machine = tampered.machine;
    let expected_obligation = tampered.obligation;
    tampered.fingerprint[31] ^= 0x01;
    assert!(
        matches!(
            EvidenceSealValidator::validate_all_seals(
                psi_artifact.semantic_module(),
                &tampered_seals,
                false,
            ),
            Err(EvidenceSealValidationError::SealMismatch {
                machine,
                obligation,
                ..
            }) if machine == expected_machine && obligation == expected_obligation
        ),
        "workload `{workload_name}` must reject tampered seal fingerprint"
    );

    let truncated = truncate_psioevd(&psi_bytes, 12);
    let truncated_error = CanonicalTerminalArtifact::from_bytes(&truncated)
        .expect_err("workload accepted truncated PSIOEVD section");
    assert_eq!(
        truncated_error,
        CanonicalTerminalArtifactError::Semantic(CodecError::UnexpectedEnd),
        "workload `{workload_name}` unexpected error on truncated PSIOEVD: {truncated_error:?}"
    );

    FactTransportReportRow {
        implementation: "rust",
        boundary: "stage07_psi_publication_seals",
        workload: workload_name.to_string(),
        supported: seal_count,
        unsupported: 0,
        unresolved: 0,
        inapplicable: 0,
        facts_in: seal_count,
        preserved: seal_count,
        ..Default::default()
    }
    .emit();
}

#[test]
fn tier4_workload_floor_seals_and_tamper() {
    verify_corpus_workload_seals_and_tamper("floor");
}

#[test]
fn tier4_workload_generics_heavy_seals_and_tamper() {
    verify_corpus_workload_seals_and_tamper("generics_heavy");
}

#[test]
fn tier4_workload_codegen_heavy_seals_and_tamper() {
    verify_corpus_workload_seals_and_tamper("codegen_heavy");
}

/// Runs Pass A (default) vs Pass B (audited) inside a fresh single-threaded child process
/// for one workload so process-global `CompileWorkCounters` and `/proc/self/status` `VmHWM`
/// are 100% isolated from sibling parallel Rust test threads.
fn run_isolated_m8_telemetry_workload(workload_name: &str) {
    let manifest = repo_root()
        .join("tools/bench/workloads")
        .join(workload_name)
        .join("build.omg");

    // Pass A: Default build (validators: None, CompileTimings::default())
    let default_bundle = compile_project_to_psi_and_native(&manifest, None, false);
    assert!(
        default_bundle.validations.is_empty(),
        "default build of `{workload_name}` must run zero stage validators"
    );
    assert!(
        default_bundle.timings.phases().is_empty(),
        "default build of `{workload_name}` must record zero CompileTimings phases"
    );
    let default_rss = read_proc_self_vm_hwm_kib();

    // Pass B: Audited build (validators: Some(&all), CompileTimings::enabled())
    let all_validators = StageValidatorRequest::from_exact_names([], true).unwrap();
    let audited_bundle = compile_project_to_psi_and_native(&manifest, Some(&all_validators), true);
    assert_eq!(
        audited_bundle.validations.len(),
        StageValidator::ROSTER.len()
    );
    assert!(
        !audited_bundle.timings.phases().is_empty(),
        "audited build of `{workload_name}` with CompileTimings::enabled() must record phases"
    );
    assert!(
        audited_bundle
            .validations
            .iter()
            .all(|row| row.result == StageValidationResult::Passed)
    );
    let audited_rss = read_proc_self_vm_hwm_kib();

    let psi_identical = default_bundle.psi_bytes == audited_bundle.psi_bytes;
    let native_identical = default_bundle.native_bytes == audited_bundle.native_bytes;
    assert!(
        psi_identical,
        "audited build perturbed .psi bytes on `{workload_name}`"
    );
    assert!(
        native_identical,
        "audited build perturbed native executable bytes on `{workload_name}`"
    );

    // Deterministic M8 work-counter invariance (isolated single-threaded child process):
    assert!(
        default_bundle.counters.kernel_verifications > 0,
        "M8: expected non-zero Stage 06 kernel verifications on `{workload_name}`"
    );
    assert_eq!(
        default_bundle.counters.kernel_verifications, audited_bundle.counters.kernel_verifications,
        "M8: audited build duplicated Stage 06 kernel verifications on `{workload_name}`"
    );
    assert_eq!(
        default_bundle.counters.join_prepares, audited_bundle.counters.join_prepares,
        "M8: audited build duplicated Stage 06 join prepares on `{workload_name}`"
    );
    assert_eq!(
        default_bundle.counters.compile_time_judgments,
        audited_bundle.counters.compile_time_judgments,
        "M8: audited build duplicated compile-time judgments on `{workload_name}`"
    );

    FactTransportTelemetryRow {
        workload: workload_name.to_string(),
        mode: "default",
        wall_ms: default_bundle.wall_ms,
        peak_rss_kib: default_rss,
        psi_bytes: default_bundle.psi_bytes.len(),
        native_bytes: default_bundle.native_bytes.len(),
        seal_count: default_bundle.seal_count,
        kernel_verifications: default_bundle.counters.kernel_verifications,
        join_prepares: default_bundle.counters.join_prepares,
        compile_time_judgments: default_bundle.counters.compile_time_judgments,
        byte_identical: psi_identical && native_identical,
    }
    .emit();

    FactTransportTelemetryRow {
        workload: workload_name.to_string(),
        mode: "audited",
        wall_ms: audited_bundle.wall_ms,
        peak_rss_kib: audited_rss,
        psi_bytes: audited_bundle.psi_bytes.len(),
        native_bytes: audited_bundle.native_bytes.len(),
        seal_count: audited_bundle.seal_count,
        kernel_verifications: audited_bundle.counters.kernel_verifications,
        join_prepares: audited_bundle.counters.join_prepares,
        compile_time_judgments: audited_bundle.counters.compile_time_judgments,
        byte_identical: psi_identical && native_identical,
    }
    .emit();
}

/// Measures `M8` default-build overhead and work counters in per-workload isolated child
/// processes so parallel test execution never contaminates `CompileWorkCounters` or `VmHWM`.
/// Note: `--test-threads=1` on the outer runner is still recommended for wall-clock `wall_ms`.
#[test]
fn tier4_m8_zero_default_overhead_and_telemetry() {
    if let Ok(workload_name) = std::env::var("OMEGA_M8_TELEMETRY_CHILD") {
        run_isolated_m8_telemetry_workload(&workload_name);
        return;
    }

    let test_executable =
        std::env::current_exe().expect("resolve current fact_transport test executable");
    for workload_name in ["floor", "generics_heavy"] {
        let output = Command::new(&test_executable)
            .args([
                "--exact",
                "tier4_corpus_and_telemetry::tier4_m8_zero_default_overhead_and_telemetry",
                "--nocapture",
                "--test-threads=1",
            ])
            .env("OMEGA_M8_TELEMETRY_CHILD", workload_name)
            .stdin(Stdio::null())
            .output()
            .expect("spawn isolated M8 telemetry child process");

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success(),
            "isolated M8 telemetry child failed for `{workload_name}`:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );

        let mut telemetry_lines = 0usize;
        for line in stdout.lines() {
            if let Some(marker_offset) = line.find("[fact-transport-telemetry]") {
                println!("{}", &line[marker_offset..]);
                telemetry_lines += 1;
            }
        }
        assert_eq!(
            telemetry_lines, 2,
            "expected exactly 2 telemetry rows (default + audited) for `{workload_name}`, got {telemetry_lines}:\n{stdout}"
        );
    }
}

#[test]
fn tier4_native_fact_transport_closure_gate() {
    verify_live_workload(
        "duplicate_exact_defs",
        &fixtures_root().join("tier3/duplicate_exact_defs/build.omg"),
    );
}

#[test]
fn tier4_native_fact_transport_closure_gate_generics() {
    verify_live_workload(
        "generics_heavy",
        &repo_root().join("tools/bench/workloads/generics_heavy/build.omg"),
    );
}

#[test]
fn tier4_native_fact_transport_packet_checksum_loop() {
    // Compiling the nested checksum loops in debug mode exceeds the test
    // harness's small stack. Match the compiler's 8 MiB worker stack.
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(|| {
            verify_live_workload(
                "segmented_packet_checksum",
                &repo_root()
                    .join("samples/programs/collections/segmented_packet_checksum/build.omg"),
            );
        })
        .expect("spawn checksum compiler worker")
        .join()
        .expect("checksum compiler worker failed");
}

fn fact_probe_manifest(workload: &str) -> std::path::PathBuf {
    repo_root().join(concat!(
        "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/",
        "02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/"
    )).join(workload).join("build.omg")
}

#[test]
fn tier4_native_fact_transport_closure_gate_fact_probes() {
    verify_live_workload("fact_probes", &fact_probe_manifest("fact_probes"));
}

#[test]
fn tier4_native_fact_transport_closure_gate_range_sweep() {
    verify_live_workload("range_sweep", &fact_probe_manifest("range_sweep"));
}

#[test]
fn tier4_native_fact_transport_returned_range() {
    check_range_program(
        "returned_range",
        &[RangeProbe {
            bounded: "mix",
            controls: &["control"],
            parameter: None,
        }],
    );
}

#[test]
fn tier4_native_fact_transport_private_range() {
    check_private_ranges("private_range");
}

#[test]
fn tier4_native_fact_transport_forwarded_range() {
    check_private_ranges("forwarded_range");
}

#[test]
fn tier4_native_fact_transport_guarded_argument() {
    check_private_ranges("guarded_argument");
}

#[test]
fn tier4_native_fact_transport_carried_range() {
    check_private_ranges("carried_range");
}

#[test]
fn tier4_native_fact_transport_rotating_range() {
    check_private_probes(
        "rotating_range",
        &[RangeProbe {
            bounded: "byte_merge",
            controls: &["wide_merge"],
            parameter: Some((0, 9)),
        }],
    );
}

#[test]
fn tier4_native_fact_transport_view_extent() {
    // A mutable byte view permits byte writes. The descriptor's length
    // remains fixed. Inspect the real selected body and change only the
    // correspondence between the formal parameter and the target place.
    let (bundle, retained) = verify_live_workload_with_selections(
        "view_extent",
        &fact_probe_manifest("view_extent"),
        &baseline_cleanup_selections(),
    );
    let root = retained.archive.root().expect("retained view body");
    let current = root.target_operations.target_for_correspondence();
    let execution = current.execution_plan().plan();
    let audit = |plan| {
        published_object_verification::fact_transport::audit_fact_transport_snapshot(
            current.lowering_facts().module(),
            current.optimized().plan(),
            plan,
            &root.selection.selected,
            true,
        )
    };
    let original = audit(execution);
    assert_eq!(original.silent_substitution_count(), 0, "{original:?}");
    assert!(original.exact_tokens_equivalent_inputs > 0);
    let mut changed = execution.clone();
    let module = bundle.psi.semantic_module();
    let fill = module
        .machines
        .iter()
        .find(|machine| machine_has_name(module, machine, "fill"))
        .expect("fill");
    let function = changed
        .scalar_slabs
        .iter_mut()
        .find(|candidate_function| candidate_function.header().machine == fill.id)
        .unwrap();
    let structural = function.header_mut().structural.as_mut().unwrap();
    let mut parameters = structural.parameters.to_vec();
    parameters[0].target.place =
        semantic_vocabulary::PlaceId::new(parameters[0].semantic.place.get() + 1).unwrap();
    structural.parameters = parameters.into();
    let rejected = audit(&changed);
    assert!(rejected.silent_substitution_count() > 0, "{rejected:?}");
    assert!(rejected.denominators_conserved());
}

#[test]
fn tier4_native_fact_transport_distinct_views() {
    let (bundle, retained) = verify_live_workload_with_selections(
        "distinct_views",
        &fact_probe_manifest("distinct_views"),
        &baseline_cleanup_selections(),
    );
    let module = bundle.psi.semantic_module();
    let machine = |name: &str| {
        module
            .machines
            .iter()
            .find(|candidate_machine| machine_has_name(module, candidate_machine, name))
            .unwrap_or_else(|| panic!("missing {name}"))
            .id
    };
    let root = retained.archive.root().expect("retained views");
    let current = root.target_operations.target_for_correspondence();
    let audit = |plan| {
        published_object_verification::fact_transport::audit_fact_transport_snapshot(
            current.lowering_facts().module(),
            current.optimized().plan(),
            current.execution_plan().plan(),
            plan,
            true,
        )
    };
    // The two exact subtractions share a position, but read different
    // descriptor lengths. Replace only one input, leaving both proofs intact.
    let original = audit(root.selection.selected.as_ref());
    assert_eq!(original.silent_substitution_count(), 0, "{original:?}");
    let mut selected = (*root.selection.selected).clone();
    {
        let remaining = selected
            .functions
            .iter_mut()
            .find(|function| function.machine == machine("remaining"))
            .unwrap();
        let mut differences = remaining
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.instructions)
            .filter(|instruction| {
                !instruction.provenance.obligations.is_empty()
                    && instruction.vreg_uses().count() == 2
            });
        let first = differences.next().expect("first subtraction");
        let second = differences.next().expect("second subtraction");
        assert!(differences.next().is_none());
        let prefix = first.vreg_uses().next().unwrap();
        let whole = second.vreg_uses().next().unwrap();
        assert_ne!(prefix, whole);
        assert_eq!(first.vreg_uses().nth(1), second.vreg_uses().nth(1));
        second
            .operands
            .iter_mut()
            .find(|operand| operand.access.reads())
            .unwrap()
            .virtual_register = prefix;
    }
    let rejected = audit(&selected);
    assert!(rejected.silent_substitution_count() > 0, "{rejected:?}");
    assert!(rejected.denominators_conserved());

    check_byte_comparisons(
        &bundle,
        &retained,
        &[
            ("full_check", "prefix_check"),
            ("write_here", "write_other"),
        ],
    );
}

#[test]
fn tier4_native_fact_transport_paired_reads() {
    let (bundle, retained) = verify_live_workload_with_selections(
        "paired_reads",
        &fact_probe_manifest("paired_reads"),
        &baseline_cleanup_selections(),
    );
    let root = retained.archive.root().expect("retained reads");
    let current = root.target_operations.target_for_correspondence();
    let module = current.lowering_facts().module();
    let audit = |plan| {
        published_object_verification::fact_transport::audit_fact_transport_snapshot(
            module,
            current.optimized().plan(),
            current.execution_plan().plan(),
            plan,
            true,
        )
    };
    let mut selected = (*root.selection.selected).clone();
    let mut ranges = selected.contracts.proved_value_ranges().clone();
    let mut orders = Vec::new();
    for machine in &module.machines {
        let proofs = ranges.sealed_index_orders(machine.id);
        orders.extend_from_slice(proofs);
        if machine_has_name(module, machine, "first_bound")
            || machine_has_name(module, machine, "same_index")
        {
            let [first, second] = proofs else {
                panic!("expected the two live reads, got {proofs:?}");
            };
            assert_ne!(first.operation, second.operation);
            assert_ne!(first.obligation, second.obligation);
            assert_ne!(first.length, second.length);
            assert_ne!(first.accepted_fact, second.accepted_fact);
            assert_eq!(
                first.index == second.index,
                machine_has_name(module, machine, "same_index")
            );
        }
    }
    // Two real seals, one index. Swap only the accepted identities. Counts,
    // operands, obligations, operation IDs and both load instructions remain.
    let same = module
        .machines
        .iter()
        .find(|machine| machine_has_name(module, machine, "same_index"))
        .unwrap()
        .id;
    let mut shared = orders.iter_mut().filter(|order| order.machine == same);
    let first = shared.next().unwrap();
    let second = shared.next().unwrap();
    std::mem::swap(&mut first.accepted_fact, &mut second.accepted_fact);
    let original = audit(root.selection.selected.as_ref());
    assert_eq!(original.silent_substitution_count(), 0, "{original:?}");
    ranges.set_sealed_index_orders(orders);
    selected.contracts = std::sync::Arc::new(
        (*selected.contracts)
            .clone()
            .with_proved_value_ranges(ranges),
    );
    let swapped = audit(&selected);
    assert_eq!(
        swapped.sealed_index_orders_in,
        original.sealed_index_orders_in
    );
    assert_eq!(swapped.sealed_index_orders_substituted, 2, "{swapped:?}");
    assert!(swapped.denominators_conserved());
    check_byte_comparisons(
        &bundle,
        &retained,
        &[
            ("first_bound", "crossed"),
            ("second_bound", "crossed"),
            ("same_index", "crossed"),
        ],
    );
}

fn check_byte_comparisons(
    bundle: &ProjectBuildBundle,
    retained: &RetainedNativeAuditBody,
    cases: &[(&str, &str)],
) {
    let module = bundle.psi.semantic_module();
    let machine = |name: &str| {
        module
            .machines
            .iter()
            .find(|candidate_machine| machine_has_name(module, candidate_machine, name))
            .unwrap_or_else(|| panic!("missing {name}"))
            .id
    };
    let arm = emit_retained_native_body_for_audit(
        bundle.psi.clone(),
        TargetProfile::LinuxArm64,
        &baseline_cleanup_selections(),
    );
    for body in [retained, &arm] {
        let selection = &body.archive.root().unwrap().selection;
        for plan in [
            &selection.after_addressing,
            &selection.after_structural,
            &selection.optimized,
        ] {
            let work = |name| {
                plan.function(machine(name))
                    .unwrap()
                    .blocks
                    .iter()
                    .map(|block| block.instructions.len() + 1)
                    .sum::<usize>()
            };
            for &(same, other) in cases {
                let bounded = work(same);
                let control = work(other);
                assert!(
                    bounded < control,
                    "{:?}: {same}={bounded}, {other}={control}",
                    plan.target
                );
            }
        }
    }
    let result = run_psi_artifact(&bundle.psi, false).expect("run byte comparisons");
    assert_eq!(result.0, 0);
    assert!(result.1.is_empty() && result.2.is_empty());
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert_eq!(
        crate::harness::run_native_executable(&bundle.native_bytes),
        result
    );
}

#[test]
fn tier4_native_fact_transport_hoisted_lengths() {
    let manifest = repo_root().join("samples/programs/collections/masked_pattern_search/build.omg");
    let (bundle, retained) = verify_live_workload_with_selections(
        "masked_pattern_search",
        &manifest,
        &baseline_cleanup_selections(),
    );
    let root = retained.archive.root().expect("retained search body");
    let current = root.target_operations.target_for_correspondence();
    let audit = |plan| {
        published_object_verification::fact_transport::audit_fact_transport_snapshot(
            current.lowering_facts().module(),
            current.optimized().plan(),
            current.execution_plan().plan(),
            plan,
            true,
        )
    };
    let mut selected = (*root.selection.selected).clone();
    let original = audit(root.selection.selected.as_ref());
    assert_eq!(original.silent_substitution_count(), 0, "{original:?}");

    // Byte and pattern lengths occupy the same word in different descriptors.
    // Keep the recorded access and its type but load from the other base.
    let mut changed = 0;
    for function in selected.functions.iter_mut() {
        let entry = function.block(function.entry_block).unwrap();
        let mut lengths = Vec::new();
        for access in &function.memory_accesses {
            if access.byte_offset == 8
                && access.byte_count == 8
                && let Some(load) = entry.instruction(access.instruction)
                && load.vreg_uses().count() == 1
                && load.vreg_defs().count() == 1
                && load.provenance.operations.is_empty()
            {
                lengths.push((load.id, access.place, load.vreg_uses().next().unwrap()));
            }
        }
        let [(first, first_place, base), (_, second_place, other)] = lengths.as_slice() else {
            continue;
        };
        if first_place == second_place || base == other {
            continue;
        }
        let entry_id = function.entry_block;
        let load = function
            .blocks
            .iter_mut()
            .find(|block| block.id == entry_id)
            .unwrap()
            .instructions
            .iter_mut()
            .find(|row| row.id == *first)
            .unwrap();
        load.operands
            .iter_mut()
            .find(|operand| operand.access.reads())
            .unwrap()
            .virtual_register = *other;
        changed += 1;
    }
    assert!(changed > 0, "expected two hoisted descriptor lengths");
    let rejected = audit(&selected);
    assert!(rejected.silent_substitution_count() > 0, "{rejected:?}");
    assert!(rejected.denominators_conserved());
    let result = run_psi_artifact(&bundle.psi, false).expect("run pattern search");
    assert_eq!(result.0, 0);
    assert!(result.1.is_empty() && result.2.is_empty());
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert_eq!(
        crate::harness::run_native_executable(&bundle.native_bytes),
        result
    );
}

#[test]
fn tier4_native_fact_transport_widened_sum() {
    use operation_evidence::provenance::ValueDefinitionSite;

    let (bundle, retained) =
        verify_live_workload("widened_sum", &fact_probe_manifest("widened_sum"));
    let module = bundle.psi.semantic_module();
    let sum = module
        .machines
        .iter()
        .find(|owner| machine_has_name(module, owner, "sum_words"))
        .unwrap()
        .id;
    let arm = emit_retained_native_body_for_audit(
        bundle.psi.clone(),
        TargetProfile::LinuxArm64,
        &OptimizationSelections::default(),
    );
    for body in [&retained, &arm] {
        let root = body.archive.root().expect("widened sum");
        let current = root.target_operations.target_for_correspondence();
        let audit = |plan| {
            published_object_verification::fact_transport::audit_fact_transport_snapshot(
                current.lowering_facts().module(),
                current.optimized().plan(),
                current.execution_plan().plan(),
                plan,
                true,
            )
        };
        let mut selected = (*root.selection.selected).clone();
        let original = audit(root.selection.selected.as_ref());
        assert_eq!(original.silent_substitution_count(), 0, "{original:?}");
        assert!(original.exact_tokens_equivalent_inputs > 0, "{original:?}");
        // Exchange only the first input. The third word has the right type
        // and is also live. It does not define either of the two addends.
        let function = selected
            .functions
            .iter_mut()
            .find(|function| function.machine == sum)
            .unwrap();
        let spare = function
            .virtual_registers
            .iter()
            .find(|register| {
                register.origin.is_entry_defined()
                    && register.definition_site == Some(ValueDefinitionSite::FunctionParameter(2))
            })
            .unwrap()
            .id;
        let add = function
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.instructions)
            .find(|instruction| {
                !instruction.provenance.obligations.is_empty()
                    && instruction.vreg_uses().count() == 2
            })
            .expect("exact addition");
        assert!(add.vreg_uses().all(|id| id != spare));
        add.operands
            .iter_mut()
            .find(|operand| operand.access.reads())
            .unwrap()
            .virtual_register = spare;
        let changed = audit(&selected);
        assert_eq!(changed.exact_tokens_substituted, 1, "{changed:?}");
        assert!(changed.denominators_conserved());
    }
    let result = run_psi_artifact(&bundle.psi, false).expect("run widened sum");
    assert_eq!(result.0, 0);
    assert!(result.1.is_empty() && result.2.is_empty());
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert_eq!(
        crate::harness::run_native_executable(&bundle.native_bytes),
        result
    );
}

#[test]
fn tier4_native_fact_transport_mixed_argument() {
    check_private_probes(
        "mixed_argument",
        &[
            RangeProbe {
                bounded: "byte_merge",
                controls: &["wide_merge"],
                parameter: Some((0, 0)),
            },
            RangeProbe {
                bounded: "byte_last",
                controls: &["wide_last"],
                parameter: Some((1, 0)),
            },
        ],
    );
}

fn check_private_ranges(name: &'static str) {
    check_private_probes(
        name,
        &[RangeProbe {
            bounded: "byte_merge",
            controls: &["wide_merge", "extra_merge"],
            parameter: Some((0, 0)),
        }],
    );
}

fn check_private_probes(name: &'static str, probes: &'static [RangeProbe]) {
    // Like the packet checksum, this multi-machine program needs the
    // compiler worker's stack while building debug representations.
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(move || check_range_program(name, probes))
        .expect("spawn private range compiler worker")
        .join()
        .expect("private range compiler worker failed");
}

// For private callees, check the logical scalar slot independently of
// the optimized instruction count. The return probe has no entry bound.
struct RangeProbe {
    bounded: &'static str,
    controls: &'static [&'static str],
    // The slot and the lower bound shared by both routes.
    parameter: Option<(u32, i128)>,
}

fn check_range_program(name: &str, probes: &[RangeProbe]) {
    let selections = baseline_cleanup_selections();
    let (bundle, retained) =
        verify_live_workload_with_selections(name, &fact_probe_manifest(name), &selections);
    let arm = emit_retained_native_body_for_audit(
        bundle.psi.clone(),
        TargetProfile::LinuxArm64,
        &selections,
    );
    // On Arm64 the shift is already part of the AND. An x64-only
    // comparison would miss loss of the range on that combined operation.
    for body in [&retained, &arm] {
        for probe in probes {
            assert_range_reduces_work(&bundle, body, probe);
        }
    }

    let (exit, stdout, stderr) =
        run_psi_artifact(&bundle.psi, false).expect("execute the range probes in Psi");
    assert_eq!(exit, 0);
    assert!(stdout.is_empty() && stderr.is_empty());
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert_eq!(
        crate::harness::run_native_executable(&bundle.native_bytes),
        (exit, stdout, stderr)
    );
}

fn assert_range_reduces_work(
    bundle: &ProjectBuildBundle,
    retained: &RetainedNativeAuditBody,
    probe: &RangeProbe,
) {
    let module = bundle.psi.semantic_module();
    let root = retained.archive.root().expect("retained return-range body");
    let checked_machine = |name: &str, max: i128| {
        let machine = module
            .machines
            .iter()
            .find(|candidate| machine_has_name(module, candidate, name))
            .unwrap_or_else(|| panic!("missing machine {name}"));
        if let Some((parameter, min)) = probe.parameter {
            use operation_evidence::provenance::ValueDefinitionSite;
            // These bounds arise at selection. Check the actual plans up to
            // the graph consumer, which can eliminate the value entirely.
            let selection = &root.selection;
            for (stage, plan) in [
                ("selection", &selection.selected),
                ("SIMD normalization", &selection.after_simd),
            ] {
                let selected = plan
                    .function(machine.id)
                    .unwrap_or_else(|| panic!("missing {name} at {stage}"));
                let entry = selected
                    .virtual_registers
                    .iter()
                    .find(|register| {
                        register.origin.is_entry_defined()
                            && register.definition_site
                                == Some(ValueDefinitionSite::FunctionParameter(parameter))
                    })
                    .unwrap_or_else(|| {
                        panic!("missing scalar parameter {parameter} in {name} at {stage}")
                    });
                let ranges = plan
                    .contracts
                    .selected_value_ranges(machine.id)
                    .unwrap_or_else(|| panic!("no selected ranges for {name} at {stage}"));
                let range = ranges
                    .register_range(entry.id)
                    .unwrap_or_else(|| panic!("no entry range for {name} at {stage}"));
                assert_eq!(
                    (range.min, range.max),
                    (min, max),
                    "{name} at {stage} on {:?}",
                    plan.target
                );
                // A later call can read a canonical copy even when the entry
                // register itself has no other uses. Check every projected copy.
                for register in &selected.virtual_registers {
                    if register.id != entry.id
                        && register.definition_site == entry.definition_site
                        && register.scalar_type == entry.scalar_type
                        && let Some(copy) = ranges.register_range(register.id)
                    {
                        assert!(
                            copy.min >= range.min && copy.max <= range.max,
                            "stale parameter copy in {name} at {stage} on {:?}: {copy:?}",
                            plan.target
                        );
                    }
                }
            }
        }
        machine.id
    };
    let bounded = checked_machine(probe.bounded, 255);
    for &control in probe.controls {
        let wider = checked_machine(control, 256);
        // Explicit graph extraction (`SelectedBoundedExactExtraction`) runs in
        // structural rewrites (baseline addressing no longer runs `aegraph`).
        // Compare actual work at each output after the graph consumer runs.
        for (stage, plan) in [
            ("structural rewrites", &root.selection.after_structural),
            ("optimization", &root.selection.optimized),
        ] {
            let work = |machine| {
                plan.function(machine)
                    .unwrap_or_else(|| panic!("missing {machine:?} at {stage}"))
                    .blocks
                    .iter()
                    .map(|block| block.instructions.len())
                    .sum::<usize>()
            };
            let (short, long) = (work(bounded), work(wider));
            assert!(
                short < long,
                "expected less work at {stage} on {:?}, {}={short}, {control}={long}",
                plan.target,
                probe.bounded,
            );
        }
    }
}

// Explicit baseline scalar-cleanup rules gated behind opt-in optimization
// selections so fact-transport reduction and hoisting checks exercise the
// actual Stage 01/02 consumers rather than the empty-selection identity path.
fn baseline_cleanup_selections() -> OptimizationSelections {
    OptimizationSelections::new([
        optimization_core::Optimization::InvariantBlockParameterElimination,
        optimization_core::Optimization::TargetTailCallOptimization,
        optimization_core::Optimization::TargetScalarCleanup,
        optimization_core::Optimization::SelectedScalarCleanup,
        optimization_core::Optimization::SelectedBoundedExactExtraction,
    ])
    .expect("unique baseline cleanup selections")
}

fn verify_live_workload(
    workload_name: &str,
    manifest: &std::path::Path,
) -> (ProjectBuildBundle, RetainedNativeAuditBody) {
    verify_live_workload_with_selections(
        workload_name,
        manifest,
        &OptimizationSelections::default(),
    )
}

fn verify_live_workload_with_selections(
    workload_name: &str,
    manifest: &std::path::Path,
    selections: &OptimizationSelections,
) -> (ProjectBuildBundle, RetainedNativeAuditBody) {
    let (psi_artifact, _) = compile_project_to_psi_only(manifest);
    let retained_body =
        emit_retained_native_body_for_audit(psi_artifact, TargetProfile::LinuxX64, selections);
    let live_report = published_object_verification::verify_retained_fact_transport(
        retained_body.published.object(),
        &retained_body.archive,
        true,
    )
    .unwrap_or_else(|error| {
        panic!("live retained fact-transport audit failed on `{workload_name}`: {error:?}")
    });
    assert!(
        live_report.denominators_conserved(),
        "live fact-transport denominators not conserved on `{workload_name}`: {live_report:?}"
    );
    assert_eq!(live_report.unexplained_loss_count(), 0);
    assert_eq!(live_report.silent_substitution_count(), 0);
    println!(
        "{}",
        live_report.format_report_line(
            "rust",
            "stage00_to_stage11_live_retained_body",
            workload_name
        )
    );

    let request = StageValidatorRequest::from_exact_names(["FactTransportAccounting"], false)
        .expect("FactTransportAccounting must be registered");
    let result = try_compile_project_to_psi_and_native(manifest, Some(&request), false);
    let passed = result.as_ref().is_ok_and(|bundle| {
        bundle.validations.iter().any(|row| {
            row.validator.name() == "FactTransportAccounting"
                && row.result == StageValidationResult::Passed
        })
    });
    FactTransportReportRow {
        implementation: "rust",
        boundary: "stage_validator_fact_transport_accounting",
        workload: workload_name.to_string(),
        supported: usize::from(passed),
        unresolved: usize::from(!passed),
        facts_in: 1,
        preserved: usize::from(passed),
        ..Default::default()
    }
    .emit();
    let bundle = result.unwrap_or_else(|error| {
        panic!("FactTransportAccounting failed on `{workload_name}`: {error:?}")
    });
    assert!(
        passed,
        "missing successful validator on `{workload_name}`: {:?}",
        bundle.validations
    );
    assert!(
        bundle.seal_count > 0,
        "workload `{workload_name}` must publish PSIOEVD seals"
    );
    assert!(
        live_report.is_clean(true),
        "incomplete accounting on `{workload_name}`: {live_report:?}"
    );
    (bundle, retained_body)
}

// A seal fingerprint commits to its machine, obligation, proposition, ordered
// assumptions, axioms and proof. Consume each matching occurrence exactly once.
fn matched_seals(mut rust: Vec<[u8; 32]>, mut omega: Vec<[u8; 32]>) -> usize {
    rust.sort_unstable();
    omega.sort_unstable();
    let mut omega = omega.into_iter().peekable();
    let mut matched = 0;
    for seal in rust {
        while omega.next_if(|other| *other < seal).is_some() {}
        matched += usize::from(omega.next_if_eq(&seal).is_some());
    }
    matched
}

#[test]
fn tier4_seal_agreement_requires_matching_fingerprints_and_multiplicity() {
    let (a, b, c) = ([1; 32], [2; 32], [3; 32]);
    assert_eq!(matched_seals(vec![a, b], vec![b, a]), 2);
    assert_eq!(matched_seals(vec![a, b], vec![a, c]), 1);
    assert_eq!(matched_seals(vec![a, a, b], vec![a, b, b]), 2);
    assert_eq!(matched_seals(vec![a], vec![]), 0);
}

#[test]
fn tier4_rust_vs_omega_self_host_differential() {
    let manifest = repo_root().join("tools/bench/workloads/floor/build.omg");
    let (rust_psi, rust_bytes) = compile_project_to_psi_only(&manifest);
    let rust_evidence = rust_psi.published_evidence().expect("floor evidence");
    EvidenceSealValidator::validate_all_seals(
        rust_psi.semantic_module(),
        &rust_evidence.seals,
        false,
    )
    .expect("rust-produced PSIOEVD seals must pass independent validation");
    let rust_seals = rust_evidence.seals.len();
    assert!(rust_seals > 0);

    let self_host_binary = std::env::var("OMEGA_SELF_HOST_BIN")
        .ok()
        .filter(|path| !path.is_empty());

    let Some(omega_binary) = self_host_binary else {
        // Honest seal-level denominator: never hide absent self-host binary as supported!
        let row = FactTransportReportRow {
            implementation: "omega",
            boundary: "rust_vs_omega_self_host_parity",
            workload: "floor".to_string(),
            supported: 0,
            unsupported: 0,
            unresolved: rust_seals,
            inapplicable: 0,
            facts_in: rust_seals,
            preserved: 0,
            ..Default::default()
        };
        assert_eq!(
            row.supported + row.unsupported + row.unresolved + row.inapplicable,
            row.facts_in
        );
        row.emit();

        if is_strict_mode() {
            panic!(
                "OMEGA_FACT_TRANSPORT_STRICT=1 requires OMEGA_SELF_HOST_BIN to verify 100% Rust/Omega transport agreement"
            );
        }
        return;
    };

    // Write valid and tampered Rust-published `.psi` to temp dir and cross-inspect with Omega.
    let temporary_directory =
        platform_custody::temporary_directory::TemporaryDirectory::create("self-host-diff", false)
            .expect("create self-host temp dir");
    let valid_psi_path = temporary_directory.path().join("floor_valid.psi");
    let tampered_psi_path = temporary_directory.path().join("floor_tampered.psi");
    std::fs::write(&valid_psi_path, &rust_bytes).expect("write valid psi");
    std::fs::write(&tampered_psi_path, flip_bit_in_psioevd(&rust_bytes, 0))
        .expect("write tampered psi");

    // 1. Cross-inspection of valid Rust `.psi` MUST succeed.
    let valid_inspect = Command::new(&omega_binary)
        .current_dir(repo_root())
        .args(["psi", "inspect", "--artifact"])
        .arg(&valid_psi_path)
        .stdin(Stdio::null())
        .output()
        .expect("invoke OMEGA_SELF_HOST_BIN psi inspect on valid artifact");
    assert!(
        valid_inspect.status.success(),
        "Omega self-host failed to inspect valid Rust .psi: {}",
        String::from_utf8_lossy(&valid_inspect.stderr)
    );

    // 2. Cross-inspection of tampered `PSIOEVD\0` MUST fail closed (always strict!).
    let tampered_inspect = Command::new(&omega_binary)
        .current_dir(repo_root())
        .args(["psi", "inspect", "--artifact"])
        .arg(&tampered_psi_path)
        .stdin(Stdio::null())
        .output()
        .expect("invoke OMEGA_SELF_HOST_BIN psi inspect on tampered artifact");
    assert!(
        !tampered_inspect.status.success(),
        "Omega self-host MUST reject tampered PSIOEVD seal in Rust .psi"
    );

    // 3. Emit `.psi` using the shared CLI contract (`--emit-psi <path> --target linux_x86_64 <manifest>`).
    let omega_psi_path = temporary_directory.path().join("floor_omega.psi");
    let omega_compile = Command::new(&omega_binary)
        .current_dir(repo_root())
        .args(["--emit-psi"])
        .arg(&omega_psi_path)
        .args(["--target", "linux_x86_64"])
        .arg(&manifest)
        .stdin(Stdio::null())
        .output()
        .expect("invoke OMEGA_SELF_HOST_BIN --emit-psi to produce .psi");

    if !omega_compile.status.success() || !omega_psi_path.exists() {
        let stderr = String::from_utf8_lossy(&omega_compile.stderr);
        let stdout = String::from_utf8_lossy(&omega_compile.stdout);
        let usage_error = stderr.contains("usage:")
            || stderr.contains("unknown option")
            || stderr.contains("missing ");
        assert!(
            !usage_error && !is_strict_mode(),
            "OMEGA_SELF_HOST_BIN `--emit-psi` failed (status={}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
            omega_compile.status
        );
        eprintln!(
            "OMEGA_SELF_HOST_BIN `--emit-psi` did not emit artifact in default mode (status={}):\nstderr:\n{stderr}",
            omega_compile.status
        );
        let row = FactTransportReportRow {
            implementation: "omega",
            boundary: "rust_vs_omega_self_host_parity",
            workload: "floor".to_string(),
            supported: 0,
            unsupported: 0,
            unresolved: rust_seals,
            inapplicable: 0,
            facts_in: rust_seals,
            preserved: 0,
            ..Default::default()
        };
        assert_eq!(
            row.supported + row.unsupported + row.unresolved + row.inapplicable,
            row.facts_in
        );
        row.emit();
        return;
    }

    let omega_bytes = std::fs::read(&omega_psi_path).expect("read omega-produced .psi");
    let omega_artifact =
        CanonicalTerminalArtifact::from_bytes(&omega_bytes).expect("decode omega-produced .psi");
    let omega_fingerprints: Vec<_> = if let Some(evidence) = omega_artifact.published_evidence() {
        EvidenceSealValidator::validate_all_seals(
            omega_artifact.semantic_module(),
            &evidence.seals,
            false,
        )
        .expect("omega-produced PSIOEVD seals must pass independent validation");
        evidence.seals.iter().map(|seal| seal.fingerprint).collect()
    } else {
        Vec::new()
    };

    let omega_seals = omega_fingerprints.len();
    let matched = matched_seals(
        rust_evidence
            .seals
            .iter()
            .map(|seal| seal.fingerprint)
            .collect(),
        omega_fingerprints,
    );
    let missing = rust_seals - matched;
    let extra = omega_seals - matched;
    let total_items = matched + missing + extra;
    let row = FactTransportReportRow {
        implementation: "omega",
        boundary: "rust_vs_omega_self_host_parity",
        workload: "floor".to_string(),
        supported: matched,
        unsupported: 0,
        unresolved: missing + extra,
        inapplicable: 0,
        facts_in: total_items,
        preserved: matched,
        unexplained_loss: missing,
        silent_substitution: extra,
        ..Default::default()
    };
    assert_eq!(
        row.supported + row.unsupported + row.unresolved + row.inapplicable,
        row.facts_in
    );
    row.emit();

    if is_strict_mode() {
        assert_eq!(
            (missing, extra),
            (0, 0),
            "strict Rust/Omega seal agreement failed (rust={rust_seals}, omega={omega_seals}, matched={matched})"
        );
    }
}
