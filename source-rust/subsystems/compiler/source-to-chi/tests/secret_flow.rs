// Integration tests for `#30771`: secret flow enforcement across storage,
// joins, loops, calls, reclassifications, release isolation, erased proofs,
// post-check optimization preservation, and direct Stage 06 tamper rejection.

use chi_to_lowered_program::{
    SideTableFinishExtractedOptions, SideTableFinishRequest, finish_extracted_side_table_bodies,
    finish_lowered_side_table_compilation,
};
use lowered_program_to_checked_program::{
    AdvisoryRequest, ProofWorkPolicy, PublicationJudgmentRequest, judge_publication,
};
use optimization::PsiOptimizationSelections;
use prepared_typed_trees_to_chi::{
    SideTableExtractRequest as SideTableLoweringRequest, SideTableLoweringInput,
    build_source_origin_map, extract_side_table_bodies,
};
use semantic_vocabulary::{PackageKeyIdentity, ScalarSecrecy};
use source_admission::{SourceOrigin, SourceResolutionStratum};
use source_compiler::ParsedStageSources;
use source_compiler::representations::source_inputs::SourceMap;
use source_compiler::representations::source_symbols::SourceScopedTopLevelBinding;
use source_provenance::DependencyScope;
use std::path::Path;
use std::sync::Arc;
use symbol_resolved_trees::side_table::ResolvedSyntaxProgram;
use symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program;
use syntax_trees_to_symbol_resolved_trees::{ResolutionOptions, resolve_side_table};
use terminal_check_tables::RootPurpose;
use terminal_check_tables::compilation::{PreparedCompilation, TerminalCompilation};
use terminal_check_tables::program::Elaboration;
use terminal_psi::{OperationKind, TerminalModule, Terminator};
use typed_trees_to_prepared_typed_trees::prepare_syntax_side_table;

fn lower_side_table_compilation(
    input: SideTableLoweringInput<'_>,
    request: SideTableLoweringRequest<'_>,
) -> terminal_check_tables::Checked<chi_internal::handoff::SideTableLoweredOutput> {
    let origin_map = request.sources.map(build_source_origin_map);
    let extracted = extract_side_table_bodies(input, &request)?;
    let bodies = finish_extracted_side_table_bodies(
        extracted,
        SideTableFinishExtractedOptions {
            sources: origin_map.as_ref(),
            prelude_ledger: None,
        },
    )?;
    finish_lowered_side_table_compilation(
        bodies,
        SideTableFinishRequest {
            sources: origin_map.as_ref(),
            prelude_ledger: None,
        },
    )
}

const SECRET_CORE: &str = include_str!("../../../../../source/library/core/secret.omg");
const INDEXING_CORE: &str =
    include_str!("../../../../../source/library/core/collections/indexing.omg");

fn lower_with_secret(source: &str) -> Result<Elaboration, Vec<String>> {
    let package = PackageKeyIdentity::from_digest([0x71; 32]).unwrap();
    let mut files = SourceMap::default();
    let root = files
        .add_checked_instance(
            Path::new("product/main.omg").to_path_buf(),
            source,
            "product".into(),
            Some(package),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let secret_id = files
        .add_checked_instance(
            Path::new("core/secret.omg").to_path_buf(),
            SECRET_CORE,
            "core".into(),
            None,
            SourceOrigin::Toolchain,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let indexing_id = files
        .add_checked_instance(
            Path::new("core/collections/indexing.omg").to_path_buf(),
            INDEXING_CORE,
            "core".into(),
            None,
            SourceOrigin::Toolchain,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;

    let sources = Arc::new(files);
    let parsed = ParsedStageSources::parse(
        Arc::clone(&sources),
        vec![root, secret_id, indexing_id],
        vec![SourceScopedTopLevelBinding::file_import(
            root, secret_id, "secret",
        )],
    )
    .map_err(|errors| {
        errors
            .into_iter()
            .map(|diag| diag.message)
            .collect::<Vec<_>>()
    })?;

    let request = parsed.into_side_table_request(root).map_err(|errors| {
        errors
            .into_iter()
            .map(|diag| diag.message)
            .collect::<Vec<_>>()
    })?;
    let resolved: ResolvedSyntaxProgram =
        resolve_side_table(request.resolution, ResolutionOptions::default());
    if !resolved.is_ok() {
        return Err(resolved
            .resolution_diagnostics()
            .into_iter()
            .map(|diag| diag.message)
            .collect());
    }
    let typed = type_resolved_syntax_program(resolved);
    if !typed.is_ok() {
        return Err(typed
            .typing_diagnostics()
            .into_iter()
            .map(|diag| diag.message)
            .collect());
    }
    let prepared = prepare_syntax_side_table(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
    );
    if !prepared.is_ok() {
        return Err(prepared
            .refusals()
            .iter()
            .map(|refusal| format!("{refusal:?}"))
            .collect());
    }
    let lowered = lower_side_table_compilation(
        SideTableLoweringInput {
            syntax: &typed.ast,
            dense_index: &typed.dense_index,
            resolved: &typed.resolved,
            typed: &typed.typed,
            prepared: &prepared,
            entry_specialization: None,
        },
        SideTableLoweringRequest {
            sources: Some(sources.as_ref()),
            ..SideTableLoweringRequest::default()
        },
    )
    .map_err(|refusal| vec![format!("{refusal:?}")])?;
    Ok(lowered.elaboration)
}

fn check_module_with_selections(
    elaboration: Elaboration,
    selections: PsiOptimizationSelections,
) -> Result<TerminalModule, Vec<String>> {
    let compilation = TerminalCompilation::Prepared(PreparedCompilation::new(
        RootPurpose::Execution,
        elaboration,
    ));
    let (checked, _) = judge_publication(
        compilation,
        PublicationJudgmentRequest {
            selections,
            policy: ProofWorkPolicy::default(),
            advisories: AdvisoryRequest::Deferred,
            fact_accounting: false,
            proof_session: None,
            verified_prelude: None,
            retained_analyses: None,
        },
    )
    .map_err(|rejection| {
        rejection
            .into_diagnostics()
            .into_iter()
            .map(|diag| diag.message)
            .collect::<Vec<_>>()
    })?;
    Ok(checked.program().module().clone())
}

fn assert_checks_clean(source: &str) -> TerminalModule {
    let elaboration = lower_with_secret(source).expect("program should lower cleanly");
    check_module_with_selections(elaboration, PsiOptimizationSelections::default())
        .expect("program should pass Stage 06 checking")
}

fn assert_rejected(source: &str, context: &str) {
    let outcome = lower_with_secret(source).and_then(|elaboration| {
        check_module_with_selections(elaboration, PsiOptimizationSelections::default())
    });
    assert!(
        outcome.is_err(),
        "expected refusal for {context}, but program checked cleanly"
    );
}

#[test]
fn checked_packed_integer_preserves_secret_lanes() {
    let source = r#"
        asm machine add_rows(
            destination: @write [|secret|::Secret<u32>; 4],
            left: @[|secret|::Secret<u32>; 4],
            right: @[|secret|::Secret<u32>; 4]
        ) {
            vpaddd $destination, left, right;
            ret;
        }
        machine main() {
            let plain: [u32; 4] = [1u32, 2u32, 3u32, 4u32];
            let row: [|secret|::Secret<u32>; 4] = plain as [|secret|::Secret<u32>; 4];
            let result: [|secret|::Secret<u32>; 4];
            add_rows(@write result, @row, @row);
        }
    "#;
    for instruction in ["vpaddd", "vpxor_u32x4", "vpor_u32x4"] {
        assert_checks_clean(&source.replace("vpaddd", instruction));
    }
    for instruction in ["vpslld", "vpsrld", "vpshufd"] {
        assert_checks_clean(&source.replace(
            "vpaddd $destination, left, right",
            &format!("{instruction} $destination, left, 7"),
        ));
    }
    let public = source
        .replace("@write [|secret|::Secret<u32>", "@write [u32")
        .replace("let result: [|secret|::Secret<u32>", "let result: [u32");
    assert_rejected(&public, "packed secret release");

    let variable_shift = source
        .replace("vpaddd", "vsshlw")
        .replace("u32", "i16")
        .replace("; 4]", "; 8]")
        .replace("4i16]", "4i16, 5i16, 6i16, 7i16, 8i16]");
    let lowered = lower_with_secret(&variable_shift).expect("packed lane shifts must lower");
    let errors = check_module_with_selections(lowered, PsiOptimizationSelections::default())
        .expect_err("secret lane shift counts must be refused");
    assert!(
        errors
            .iter()
            .any(|message| message.contains("unadmitted secret packed operation")),
        "{errors:?}"
    );

    // Data-oblivious hardware crypto packed instructions preserve secret lanes
    // when the destination is secret, and still reject secret-to-public release.
    let clmul_secret = r#"
        asm machine clmul_step_secret(
            destination: @write [|secret|::Secret<u8>; 16],
            left: @[|secret|::Secret<u8>; 16],
            right: @[|secret|::Secret<u8>; 16]
        )
            crashes? Trap
        {
            vclmul_step $destination, left, right;
            ret;
        }
        machine main()
            crashes? Trap
        {
            let plain: [u8; 16] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8];
            let row: [|secret|::Secret<u8>; 16] = plain as [|secret|::Secret<u8>; 16];
            let result: [|secret|::Secret<u8>; 16];
            clmul_step_secret(@write result, @row, @row);
        }
    "#;
    assert_checks_clean(clmul_secret);
    let clmul_leak = clmul_secret
        .replace("@write [|secret|::Secret<u8>", "@write [u8")
        .replace("let result: [|secret|::Secret<u8>", "let result: [u8");
    assert_rejected(&clmul_leak, "packed secret clmul release");
}

#[test]
fn stable_classification_across_storage_joins_loops_and_calls() {
    let source = r#"
        data KeyState [copy] {
            word: |secret|::Secret<u32>;
            rounds: u32;
        }

        machine mix_word(
            left: |secret|::Secret<u32>,
            right: |secret|::Secret<u32>
        ) -> |secret|::Secret<u32> {
            (left ^ right) +% 1u32
        }

        machine update_state(state: @mutable KeyState, mask: |secret|::Secret<u32>) {
            state.word = state.word ^ mask;
        }

        machine fold_rounds(
            initial_state: KeyState,
            public_flag: bool,
            iterations: u32
        ) -> |secret|::Secret<u32>
            requires iterations <= 16u32
        {
            let initial: |secret|::Secret<u32> = match public_flag {
                true -> initial_state.word,
                false -> initial_state.word ^ (initial_state.rounds as |secret|::Secret<u32>)
            };
            mutable state: KeyState = KeyState { word: initial, rounds: initial_state.rounds };
            step(0u32, iterations, initial, @mutable state)

            machine step(
                idx: u32,
                limit: u32,
                carry: |secret|::Secret<u32>,
                state_ref: @mutable KeyState
            ) -> |secret|::Secret<u32>
                requires idx <= limit
                terminates by limit - idx
            {
                transition idx < limit {
                    true -> advance(idx, limit, carry, state_ref),
                    false -> done(carry, state_ref)
                }
            }

            machine advance(
                idx: u32,
                limit: u32,
                carry: |secret|::Secret<u32>,
                state_ref: @mutable KeyState
            ) -> |secret|::Secret<u32>
                requires idx < limit
                terminates by limit - idx
            {
                let mixed: |secret|::Secret<u32> = mix_word(carry, idx as |secret|::Secret<u32>);
                update_state(state_ref, mixed);
                step(idx + 1u32, limit, state_ref.word, state_ref)
            }

            machine done(
                final_word: |secret|::Secret<u32>,
                state_ref: @mutable KeyState
            ) -> |secret|::Secret<u32> {
                final_word ^ state_ref.word
            }
        }

        public machine main(secret_seed: |secret|::Secret<u32>, public_flag: bool) -> |secret|::Secret<u32> {
            let state: KeyState = KeyState { word: secret_seed, rounds: 4u32 };
            fold_rounds(state, public_flag, 4u32)
        }
    "#;
    let module = assert_checks_clean(source);

    // Verify checked TerminalModule preserves ScalarSecrecy::Secret on scalar parameters,
    // return values, record fields, loop-edge parameters, and ScalarClassify operations.
    let has_secret_return = module.machines.iter().any(|machine| {
        matches!(
            machine.contract.result,
            terminal_psi::TerminalMachineResult::Scalar(decl) if decl.secrecy.is_secret()
        )
    });
    assert!(
        has_secret_return,
        "expected checked machines with Secret return"
    );

    let has_secret_field = module
        .types
        .scalar_qualifications
        .fields
        .iter()
        .any(|row| row.value_type.secrecy.is_secret());
    assert!(
        has_secret_field,
        "expected Secret field in scalar_qualifications.fields"
    );

    let has_secret_block_param = module.machines.iter().any(|machine| {
        machine.blocks.iter().any(|block| {
            block
                .parameters
                .iter()
                .any(|param| param.secrecy.is_secret())
        })
    });
    assert!(
        has_secret_block_param,
        "expected Secret block parameter on loop state edge"
    );

    let has_classify = module.machines.iter().any(|machine| {
        machine.blocks.iter().any(|block| {
            block
                .operations
                .iter()
                .any(|op| matches!(op.kind, OperationKind::ScalarClassify { .. }))
        })
    });
    assert!(
        has_classify,
        "expected ScalarClassify operation in checked module"
    );
}

#[test]
fn public_lengths_and_public_indices_over_secret_arrays_and_slices() {
    let source = r#"
        machine xor_slice(
            input: @[|secret|::Secret<u8>],
            mask: |secret|::Secret<u8>
        ) -> |secret|::Secret<u8>
            requires input.length <= 64u64
        {
            step(input, mask, 0u64, 0u8 as |secret|::Secret<u8>)

            machine step(
                slice: @[|secret|::Secret<u8>],
                mask: |secret|::Secret<u8>,
                idx: u64,
                acc: |secret|::Secret<u8>
            ) -> |secret|::Secret<u8>
                requires idx <= slice.length
                terminates by slice.length - idx
            {
                transition idx < slice.length {
                    true -> next_elem(slice, mask, idx, acc),
                    false -> done(acc)
                }
            }

            machine next_elem(
                slice: @[|secret|::Secret<u8>],
                mask: |secret|::Secret<u8>,
                idx: u64,
                acc: |secret|::Secret<u8>
            ) -> |secret|::Secret<u8>
                requires idx < slice.length
                terminates by slice.length - idx
            {
                let elem: |secret|::Secret<u8> = slice[idx];
                step(slice, mask, idx + 1u64, acc ^ (elem ^ mask))
            }

            machine done(final_acc: |secret|::Secret<u8>) -> |secret|::Secret<u8> {
                final_acc
            }
        }

        machine array_roundtrip(
            plain: [u8; 4],
            plain_slice: @[u8]
        ) -> |secret|::Secret<u8>
            requires plain_slice.length == 4u64
        {
            // Zero-copy shared slice reclassification preserves public length and original slice readability.
            let secret_slice: @[|secret|::Secret<u8>] = plain_slice as @[|secret|::Secret<u8>];
            let first_public: u8 = plain_slice[0u64];
            let from_slice: |secret|::Secret<u8> = xor_slice(secret_slice, first_public as |secret|::Secret<u8>);

            // Zero-copy owned array reclassification consumes the original owned array.
            mutable secret_arr: [|secret|::Secret<u8>; 4] = plain as [|secret|::Secret<u8>; 4];
            secret_arr[0u64] = from_slice;
            secret_arr[0u64] ^ secret_arr[3u64]
        }

        public machine main(plain: [u8; 4], plain_slice: @[u8]) -> |secret|::Secret<u8>
            requires plain_slice.length == 4u64
        {
            array_roundtrip(plain, plain_slice)
        }
    "#;
    let module = assert_checks_clean(source);

    let reclassify_count: usize = module
        .machines
        .iter()
        .flat_map(|machine| machine.blocks.iter())
        .flat_map(|block| block.operations.iter())
        .filter(|op| matches!(op.kind, OperationKind::ReclassifyStorage { .. }))
        .count();
    assert!(
        reclassify_count >= 2,
        "expected ReclassifyStorage for both shared slice and owned array casts, got {reclassify_count}"
    );

    // Using the consumed owned array after `plain as [Secret<u8>; 4]` MUST be refused.
    assert_rejected(
        r#"
            public machine bad(plain: [u8; 4]) -> u8 {
                let _sec: [|secret|::Secret<u8>; 4] = plain as [|secret|::Secret<u8>; 4];
                plain[0u64]
            }
        "#,
        "use-after-move of consumed public array after owned reclassification",
    );
}

#[test]
fn declassify_returns_released_copy_without_altering_source_secrecy() {
    let source = r#"
        machine release_one(secret_value: |secret|::Secret<u32>) -> u32 {
            let released: u32 = |secret|::declassify(secret_value);
            let still_secret: |secret|::Secret<u32> = secret_value ^ (released as |secret|::Secret<u32>);
            let _kept: |secret|::Secret<u32> = still_secret;
            released
        }

        public machine main(secret_value: |secret|::Secret<u32>) -> u32 {
            release_one(secret_value)
        }
    "#;
    let module = assert_checks_clean(source);

    let has_declassify = module.machines.iter().any(|machine| {
        machine.blocks.iter().any(|block| {
            block
                .operations
                .iter()
                .any(|op| matches!(op.kind, OperationKind::ScalarDeclassify { .. }))
        })
    });
    assert!(
        has_declassify,
        "expected ScalarDeclassify operation in checked module"
    );

    // After `declassify(secret_value)`, `secret_value` itself MUST still be Secret!
    assert_rejected(
        r#"
            public machine bad(secret_value: |secret|::Secret<u32>) -> u32 {
                let _released: u32 = |secret|::declassify(secret_value);
                transition secret_value == (0u32 as |secret|::Secret<u32>) {
                    true -> 1u32,
                    false -> 0u32
                }
            }
        "#,
        "branching on original secret after declassify(secret)",
    );

    // Returning the original secret as public after releasing a copy MUST be refused.
    assert_rejected(
        r#"
            public machine bad(secret_value: |secret|::Secret<u32>) -> u32 {
                let _released: u32 = |secret|::declassify(secret_value);
                secret_value
            }
        "#,
        "returning original secret as public after declassify(secret)",
    );
}

#[test]
fn erased_proof_obligations_discharge_over_secret_values_without_runtime_branches() {
    let source = r#"
        machine bounded_add(
            a: |secret|::Secret<u32>,
            b: |secret|::Secret<u32>
        ) -> |secret|::Secret<u32>
            requires a <= 100u32, b <= 100u32
            ensures result == a + b && result <= 200u32
        {
            a + b
        }

        machine ct_max(
            a: |secret|::Secret<u32>,
            b: |secret|::Secret<u32>
        ) -> |secret|::Secret<u32>
            ensures result >= a && result >= b
        {
            |secret|::select(a >= b, a, b)
        }

        machine classified_add_from_public(
            x: u32
        ) -> |secret|::Secret<u32>
            requires x <= 50u32
            ensures result == x + 10u32
        {
            let sx: |secret|::Secret<u32> = x as |secret|::Secret<u32>;
            sx + (10u32 as |secret|::Secret<u32>)
        }

        machine generic_add<const S: |secret|::Secrecy>(
            a: |secret|::Classified<u32, S>,
            b: |secret|::Classified<u32, S>
        ) -> |secret|::Classified<u32, S>
            requires a <= 100u32, b <= 100u32
            ensures result == a + b
        {
            a + b
        }

        public machine main(
            a: |secret|::Secret<u32>,
            b: |secret|::Secret<u32>,
            pub_x: u32
        ) -> |secret|::Secret<u32>
            requires a <= 100u32, b <= 100u32, pub_x <= 50u32
        {
            let sum_secret: |secret|::Secret<u32> = bounded_add(a, b);
            let max_secret: |secret|::Secret<u32> = ct_max(a, b);
            let from_pub: |secret|::Secret<u32> = classified_add_from_public(pub_x);
            let gen_pub: u32 = generic_add(pub_x, 10u32);
            let gen_sec: |secret|::Secret<u32> = generic_add(a, b);
            (sum_secret ^ max_secret) ^ (from_pub ^ gen_sec) ^ (gen_pub as |secret|::Secret<u32>)
        }
    "#;
    let module = assert_checks_clean(source);

    // Verify ZERO conditional branches exist anywhere in the checked module (all proof
    // obligations over secret arithmetic and select discharged purely at compile time).
    let conditional_count: usize = module
        .machines
        .iter()
        .flat_map(|machine| machine.blocks.iter())
        .filter(|block| matches!(block.terminator, Terminator::Conditional { .. }))
        .count();
    assert_eq!(
        conditional_count, 0,
        "erased secret proofs and branchless select must emit zero runtime conditional branches"
    );

    let has_select = module.machines.iter().any(|machine| {
        machine.blocks.iter().any(|block| {
            block
                .operations
                .iter()
                .any(|op| matches!(op.kind, OperationKind::ScalarSelect { .. }))
        })
    });
    assert!(
        has_select,
        "expected ScalarSelect operation in checked module"
    );

    // Negative twin 1: unproved exact addition on secret values MUST be refused by proof discharge.
    assert_rejected(
        r#"
            public machine bad(a: |secret|::Secret<u32>, b: |secret|::Secret<u32>) -> |secret|::Secret<u32> {
                a + b
            }
        "#,
        "unproved exact addition overflow on secret values",
    );

    // Negative twin 2: trapping arithmetic on secret values MUST be refused.
    assert_rejected(
        r#"
            public machine bad(a: |secret|::Secret<u32>, b: |secret|::Secret<u32>) -> |secret|::Secret<u32> {
                a +? b
            }
        "#,
        "trapping addition on secret values",
    );
}

#[test]
fn refuses_secret_control_indices_shifts_div_traps_and_mutable_handback() {
    // Secret slice index rejected.
    assert_rejected(
        r#"
            public machine bad(data: @[u8], idx: |secret|::Secret<u64>) -> u8
                requires idx < data.length
            {
                data[idx]
            }
        "#,
        "secret index into public slice",
    );

    // Secret array index rejected.
    assert_rejected(
        r#"
            public machine bad(arr: [|secret|::Secret<u8>; 4], idx: |secret|::Secret<u64>) -> |secret|::Secret<u8>
                requires idx < 4u64
            {
                arr[idx]
            }
        "#,
        "secret index into secret array",
    );

    // Secret shift count rejected.
    assert_rejected(
        r#"
            public machine bad(a: |secret|::Secret<u32>, s: |secret|::Secret<u32>) -> |secret|::Secret<u32>
                requires s < 32u32
            {
                a << s
            }
        "#,
        "secret shift count",
    );

    // Secret division rejected.
    assert_rejected(
        r#"
            public machine bad(a: |secret|::Secret<u32>) -> |secret|::Secret<u32> {
                a / 3u32
            }
        "#,
        "division on secret value",
    );

    // Stripping secrecy through widening rejected.
    assert_rejected(
        r#"
            public machine bad(a: |secret|::Secret<u8>) -> u32 {
                a as u32
            }
        "#,
        "stripping secrecy through integer widening cast",
    );

    // Mutable public-to-secret handback rejected directly.
    assert_rejected(
        r#"
            public machine bad(slot: @mutable u32) -> @mutable |secret|::Secret<u32> {
                slot as @mutable |secret|::Secret<u32>
            }
        "#,
        "mutable public-to-secret borrow cast",
    );

    // Mutable slice public-to-secret handback rejected.
    assert_rejected(
        r#"
            public machine bad(buf: @mutable [u8]) -> @mutable [|secret|::Secret<u8>] {
                buf as @mutable [|secret|::Secret<u8>]
            }
        "#,
        "mutable slice public-to-secret cast",
    );

    // Stripping secrecy from a secret slice rejected.
    assert_rejected(
        r#"
            public machine bad(buf: @[|secret|::Secret<u8>]) -> @[u8] {
                buf as @[u8]
            }
        "#,
        "stripping secrecy from a secret slice with `as`",
    );

    // Stripping secrecy from an owned secret array rejected.
    assert_rejected(
        r#"
            public machine bad(arr: [|secret|::Secret<u8>; 4]) -> [u8; 4] {
                arr as [u8; 4]
            }
        "#,
        "stripping secrecy from an owned secret array with `as`",
    );

    // Raw byte view recast over a secret array rejected.
    assert_rejected(
        r#"
            public machine bad(arr: [|secret|::Secret<u32>; 2]) -> u8 {
                let raw: @[u8] = @arr as @[u8];
                raw[0u64]
            }
        "#,
        "raw byte view recast over secret storage",
    );
}

#[test]
fn stage06_secret_flow_rejects_tampered_lowered_psi() {
    // 1. Forge a secret scalar returned as a public return value.
    let mut tampered_return = lower_with_secret(
        r#"
            public machine main(x: |secret|::Secret<u32>) -> |secret|::Secret<u32> {
                x
            }
        "#,
    )
    .expect("base secret program lowers");
    for machine in &mut tampered_return.module.machines {
        if let terminal_psi::TerminalMachineResult::Scalar(ref mut result) = machine.contract.result
        {
            result.secrecy = ScalarSecrecy::Public;
        }
    }
    let err = check_module_with_selections(tampered_return, PsiOptimizationSelections::default())
        .expect_err("Stage 06 must refuse returning a Secret scalar from a Public return contract");
    assert!(
        !err.is_empty(),
        "expected Stage 06 diagnostic for stripped return secrecy"
    );

    // 2. Forge a conditional branch on a Secret Boolean.
    let mut tampered_branch = lower_with_secret(
        r#"
            public machine main(flag: bool) -> u32 {
                transition flag {
                    true -> 1u32,
                    false -> 2u32
                }
            }
        "#,
    )
    .expect("base public branch lowers");
    for machine in &mut tampered_branch.module.machines {
        for param in &mut machine.contract.parameters {
            if param.scalar_type.is_boolean() {
                param.secrecy = ScalarSecrecy::Secret;
            }
        }
    }
    let err = check_module_with_selections(tampered_branch, PsiOptimizationSelections::default())
        .expect_err("Stage 06 must refuse Terminator::Conditional on a Secret Boolean");
    assert!(
        !err.is_empty(),
        "expected Stage 06 diagnostic for secret conditional branch"
    );

    // 3. Forge a secret constant without ScalarClassify.
    let mut tampered_const = lower_with_secret(
        r#"
            public machine main() -> u32 {
                7u32
            }
        "#,
    )
    .expect("base constant lowers");
    for machine in &mut tampered_const.module.machines {
        for block in &mut machine.blocks {
            for op in &mut block.operations {
                if matches!(op.kind, OperationKind::IntegerConstant { .. })
                    && let terminal_psi::OperationResult::Scalar(ref mut decl) = op.result
                {
                    decl.secrecy = ScalarSecrecy::Secret;
                }
            }
        }
    }
    let err = check_module_with_selections(tampered_const, PsiOptimizationSelections::default())
        .expect_err("Stage 06 must refuse IntegerConstant marked Secret without ScalarClassify");
    assert!(
        !err.is_empty(),
        "expected Stage 06 diagnostic for uncertified secret constant"
    );
}
