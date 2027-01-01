// Integration tests for `#30773`: Format 341 saved Psi retention of secret types,
// operations (`ScalarSelect`, `ScalarClassify`, `ScalarDeclassify`, `ReclassifyStorage`),
// and `Declassification` reach across optimization settings, receiver tamper refusal
// without source, and compliant interpreter execution with fail-closed gates.

use optimization::{PsiOptimization, PsiOptimizationSelections};
use psi_authorization::{HostProducerTrust, authorize_terminal_artifact};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, PackageKeyIdentity, ScalarSecrecy,
    source_selections::ProductTarget,
};
use source_admission::{SourceOrigin, SourceResolutionStratum};
use source_compiler::compile_product::ProductSourceInputs;
use source_compiler::representations::source_inputs::SourceMap;
use source_compiler::representations::source_symbols::SourceScopedTopLevelBinding;
use source_compiler::{ParsedStageSources, StageSource, compile};
use source_provenance::DependencyScope;
use std::path::Path;
use std::sync::Arc;
use terminal_codec::CanonicalTerminalArtifact;
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation, TerminalProgram,
    TerminalScalarValue,
};
use terminal_psi::{OperationKind, OperationResult, TerminalModule, Terminator};
use terminal_work::WorkMeter;

const SECRET_CORE: &str = include_str!("../../../../../source/library/core/secret.omg");
const INDEXING_CORE: &str =
    include_str!("../../../../../source/library/core/collections/indexing.omg");

fn compile_secret_artifact(
    source: &str,
    optimizations: PsiOptimizationSelections,
) -> Arc<CanonicalTerminalArtifact> {
    let package = PackageKeyIdentity::from_digest([0x73; 32]).unwrap();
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

    let parsed = ParsedStageSources::parse(
        Arc::new(files),
        vec![root, secret_id, indexing_id],
        vec![SourceScopedTopLevelBinding::file_import(
            root, secret_id, "secret",
        )],
    )
    .expect("test program parses cleanly");

    let stage = StageSource {
        parsed: Arc::new(parsed),
        product: ProductSourceInputs {
            reach_policy: Default::default(),
            build_accounting: None,
            declaration_scope: None,
            build_host: ProductTarget::LinuxX86_64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: Some(package),
            root_binding_requests: &[],
            policy: Default::default(),
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations,
            proof_index_expansion_terms:
                lowered_program_to_checked_program::DEFAULT_PROOF_INDEX_EXPANSION_TERMS as u64,
            automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
        },
    };

    compile(stage, None).expect("secret program compiles and publishes cleanly")
}

fn reopen_artifact(artifact: &CanonicalTerminalArtifact) -> CanonicalTerminalArtifact {
    let bytes = artifact.to_bytes();
    let reopened = CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("Format 341 secret artifact must reopen cleanly without source");
    assert_eq!(
        reopened.to_bytes(),
        bytes,
        "reopened Format 341 artifact must re-encode identically"
    );
    reopened
}

fn entry_artifact_for_main(artifact: &CanonicalTerminalArtifact) -> CanonicalTerminalArtifact {
    let reopened = reopen_artifact(artifact);
    if reopened.semantic_module().entry.is_some() {
        return reopened;
    }
    let mut module = reopened.semantic_module().clone();
    let main_id = reopened
        .publication_metadata()
        .and_then(|pub_meta| {
            module.machines.iter().find_map(|machine| {
                let name = pub_meta.machine_provenance().exact_name(machine.id)?;
                if name == "main" || name.ends_with("::main") {
                    Some(machine.id)
                } else {
                    None
                }
            })
        })
        .expect("main machine found in publication provenance");
    module.entry = Some(terminal_psi::TargetMachineCallable::Machine(main_id));
    if let Some(main_machine) = module.machine(main_id) {
        let ceiling = main_machine.contract.published_service_ceiling.clone();
        module
            .interfaces
            .root_service_reach
            .concrete
            .extend(ceiling);
        module.interfaces.root_service_reach.concrete.sort();
        module.interfaces.root_service_reach.concrete.dedup();
    }
    let record = terminal_codec::build_identity_optimization_execution_record(&module)
        .expect("identity optimization record builds");
    let with_entry = CanonicalTerminalArtifact::from_parts(module, record, None)
        .expect("Format 341 artifact with entry builds");
    reopen_artifact(&with_entry)
}

fn run_reopened_scalar(
    artifact: &CanonicalTerminalArtifact,
    args: &[TerminalScalarValue],
) -> TerminalScalarValue {
    let reopened = entry_artifact_for_main(artifact);
    let trust = HostProducerTrust::accept("secret_wire_and_interpreter test");
    let authorized = authorize_terminal_artifact(Arc::new(reopened), Some(&trust))
        .expect("reopened artifact authorizes cleanly");
    let program = TerminalProgram::admit(&authorized);
    let mut instance = program
        .instantiate(TerminalInstantiation {
            scalar_arguments: args,
            ..TerminalInstantiation::default()
        })
        .expect("secret program instantiates cleanly in compliant interpreter");
    let mut meter = WorkMeter::with_budget(1_000_000);
    let status = instance
        .invoke(&mut meter)
        .expect("secret program executes cleanly in compliant interpreter");
    match status {
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(value)) => value,
        other => panic!("expected Complete(Scalar), got: {other:?}"),
    }
}

fn u64_arg(value: u64) -> TerminalScalarValue {
    TerminalScalarValue::Integer {
        scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        value: IntegerValue::Unsigned(u128::from(value)),
    }
}

fn u32_arg(value: u32) -> TerminalScalarValue {
    TerminalScalarValue::Integer {
        scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        value: IntegerValue::Unsigned(u128::from(value)),
    }
}

fn bool8_arg(value: bool) -> TerminalScalarValue {
    TerminalScalarValue::BooleanBits(value, semantic_vocabulary::BooleanWidth::BYTE)
}

fn reencode_tampered_module(module: TerminalModule) -> Result<CanonicalTerminalArtifact, String> {
    let record = terminal_codec::build_identity_optimization_execution_record(&module)
        .map_err(|err| format!("opt record: {err:?}"))?;
    let artifact = CanonicalTerminalArtifact::from_parts(module, record, None)
        .map_err(|err| format!("from_parts: {err:?}"))?;
    CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes())
        .map_err(|err| format!("from_bytes: {err:?}"))
}

#[test]
fn format_340_roundtrip_and_interpreter_execution_across_opt_modes() {
    let source = r#"
        data KeyState [copy] {
            acc: |secret|::Secret<u32>;
            rounds: u32;
        }

        machine mix_word(
            left: |secret|::Secret<u32>,
            right: |secret|::Secret<u32>,
            flag: |secret|::Secret<bool>
        ) -> |secret|::Secret<u32> {
            let xored: |secret|::Secret<u32> = (left ^ right) +% 1u32;
            let added: |secret|::Secret<u32> = (left +% right) ^ 7u32;
            |secret|::select(flag, xored, added)
        }

        public machine main(
            secret_a: |secret|::Secret<u32>,
            secret_b: |secret|::Secret<u32>,
            public_mask: u32
        ) -> u32
            reaches |secret|::Declassification
        {
            let cmp_eq: |secret|::Secret<bool> = secret_a == secret_b;
            let cmp_lt: |secret|::Secret<bool> = secret_a < secret_b;
            let landed_eq: |secret|::Secret<bool8> = cmp_eq as |secret|::Secret<bool8>;
            let landed_lt: |secret|::Secret<bool8> = cmp_lt as |secret|::Secret<bool8>;
            let chosen_flag: |secret|::Secret<bool> =
                |secret|::select(cmp_eq, cmp_eq, cmp_lt);
            let mixed: |secret|::Secret<u32> = mix_word(
                secret_a,
                secret_b ^ (public_mask as |secret|::Secret<u32>),
                chosen_flag
            );
            mutable state: KeyState = KeyState { acc: mixed, rounds: 3u32 };
            let folded: |secret|::Secret<u32> = state.acc ^ ((state.rounds as |secret|::Secret<u32>) +% 5u32);
            let tag_bonus: |secret|::Secret<u32> = |secret|::select(
                landed_eq == landed_lt,
                11u32 as |secret|::Secret<u32>,
                22u32 as |secret|::Secret<u32>
            );
            |secret|::declassify(folded +% tag_bonus)
        }
    "#;

    let all_opts = PsiOptimizationSelections::new(PsiOptimization::ALL).unwrap();
    for selections in [PsiOptimizationSelections::default(), all_opts] {
        let artifact = compile_secret_artifact(source, selections.clone());
        let reopened = reopen_artifact(&artifact);
        let module = reopened.semantic_module();

        // Confirm saved Psi retains secret operations and Declassification reach.
        let mut saw_select = false;
        let mut saw_classify = false;
        let mut saw_declassify = false;
        for machine in &module.machines {
            for block in &machine.blocks {
                for op in &block.operations {
                    match op.kind {
                        OperationKind::ScalarSelect { .. } => saw_select = true,
                        OperationKind::ScalarClassify { .. } => saw_classify = true,
                        OperationKind::ScalarDeclassify { .. } => saw_declassify = true,
                        _ => {}
                    }
                }
            }
        }
        assert!(
            saw_select,
            "Format 341 must retain ScalarSelect ({selections:?})"
        );
        assert!(
            saw_classify,
            "Format 341 must retain ScalarClassify ({selections:?})"
        );
        assert!(
            saw_declassify,
            "Format 341 must retain ScalarDeclassify ({selections:?})"
        );
        assert!(
            terminal_semantics::secret_flow::validate_module_admission(module).is_ok(),
            "reopened Format 341 module must pass receiver secret-flow admission ({selections:?})"
        );

        // Execute with differing secret inputs and identical public mask.
        let cases: &[(u32, u32, u32)] = &[
            (10, 10, 0x55),
            (10, 20, 0x55),
            (30, 10, 0x55),
            (0xffff_ffff, 1, 0x55),
        ];
        for &(a, b, mask) in cases {
            let b_masked = b ^ mask;
            let cmp_eq = a == b;
            let cmp_lt = a < b;
            let chosen_flag = if cmp_eq { cmp_eq } else { cmp_lt };
            let xored = (a ^ b_masked).wrapping_add(1);
            let added = a.wrapping_add(b_masked) ^ 7;
            let mixed = if chosen_flag { xored } else { added };
            let folded = mixed ^ (3u32.wrapping_add(5));
            let tag_bonus = if cmp_eq == cmp_lt { 11u32 } else { 22u32 };
            let expected = folded.wrapping_add(tag_bonus);

            let got = run_reopened_scalar(&artifact, &[u32_arg(a), u32_arg(b), u32_arg(mask)]);
            assert_eq!(
                got,
                u32_arg(expected),
                "interpreter result mismatch for ({a}, {b}, {mask}) under {selections:?}"
            );
        }
    }
}

#[test]
fn reclassify_storage_slice_and_fixed_array_roundtrip_and_execute() {
    let source = r#"
        machine sum_secret_slice(
            bytes: @[|secret|::Secret<u8>]
        ) -> |secret|::Secret<u64> {
            step(bytes, 0u64, 0u64 as |secret|::Secret<u64>)

            machine step(
                slice: @[|secret|::Secret<u8>],
                idx: u64,
                acc: |secret|::Secret<u64>
            ) -> |secret|::Secret<u64>
                requires idx <= slice.length
                terminates by slice.length - idx
            {
                transition idx < slice.length {
                    true -> step(
                        slice,
                        idx + 1u64,
                        acc +% (slice[idx] as |secret|::Secret<u64>)
                    ),
                    false -> acc
                }
            }
        }

        public machine main(extra: |secret|::Secret<u8>) -> u64
            reaches |secret|::Declassification
        {
            let plain_arr: [u8; 4] = [3u8, 5u8, 7u8, 11u8];
            let slice_view: @[|secret|::Secret<u8>] = @plain_arr[..] as @[|secret|::Secret<u8>];
            let slice_sum: |secret|::Secret<u64> = sum_secret_slice(slice_view);
            let secret_arr: [|secret|::Secret<u8>; 4] = plain_arr as [|secret|::Secret<u8>; 4];
            let elem_sum: |secret|::Secret<u64> = (secret_arr[0u64] as |secret|::Secret<u64>)
                +% (secret_arr[3u64] as |secret|::Secret<u64>)
                +% (extra as |secret|::Secret<u64>);
            |secret|::declassify(slice_sum +% elem_sum)
        }
    "#;

    let all_opts = PsiOptimizationSelections::new(PsiOptimization::ALL).unwrap();
    let artifact = compile_secret_artifact(source, all_opts);
    let reopened = reopen_artifact(&artifact);
    let saw_reclassify = reopened.semantic_module().machines.iter().any(|machine| {
        machine.blocks.iter().any(|block| {
            block
                .operations
                .iter()
                .any(|op| matches!(op.kind, OperationKind::ReclassifyStorage { .. }))
        })
    });
    assert!(
        saw_reclassify,
        "Format 341 must retain ReclassifyStorage operations"
    );

    // slice_sum = 3 + 5 + 7 + 11 = 26; elem_sum = 3 + 11 + extra = 14 + extra; total = 40 + extra
    for extra in [0u8, 1u8, 42u8, 255u8] {
        let arg = TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            value: IntegerValue::Unsigned(u128::from(extra)),
        };
        let got = run_reopened_scalar(&artifact, &[arg]);
        assert_eq!(got, u64_arg(40 + u64::from(extra)));
    }
}

#[test]
fn tampered_saved_psi_refused_without_source() {
    let source = r#"
        machine helper(x: |secret|::Secret<u64>) -> |secret|::Secret<u64> {
            x ^ (9u64 as |secret|::Secret<u64>)
        }

        public machine main(key: |secret|::Secret<u64>, flag: bool8) -> u64
            reaches |secret|::Declassification
        {
            let h: |secret|::Secret<u64> = helper(key);
            let chosen: |secret|::Secret<u64> = |secret|::select(
                (flag as |secret|::Secret<bool8>) == (true as |secret|::Secret<bool8>),
                h,
                key
            );
            |secret|::declassify(chosen)
        }
    "#;

    let artifact = compile_secret_artifact(source, PsiOptimizationSelections::default());
    let baseline = entry_artifact_for_main(&artifact);
    let base_module = baseline.semantic_module();
    assert_eq!(
        run_reopened_scalar(&artifact, &[u64_arg(0x1234), bool8_arg(true)]),
        u64_arg(0x1234 ^ 9)
    );
    assert_eq!(
        run_reopened_scalar(&artifact, &[u64_arg(0x1234), bool8_arg(false)]),
        u64_arg(0x1234)
    );

    // 1. Tamper: flip a secret operation result to Public -> refused on reopen.
    {
        let mut tampered = base_module.clone();
        let mut flipped = false;
        'outer: for machine in &mut tampered.machines {
            for block in &mut machine.blocks {
                for op in &mut block.operations {
                    if matches!(op.kind, OperationKind::ScalarSelect { .. })
                        && let OperationResult::Scalar(ref mut decl) = op.result
                        && decl.secrecy.is_secret()
                    {
                        decl.secrecy = ScalarSecrecy::Public;
                        flipped = true;
                        break 'outer;
                    }
                }
            }
        }
        assert!(flipped, "expected to find secret ScalarSelect result");
        assert!(
            reencode_tampered_module(tampered).is_err(),
            "receiver must reject ScalarSelect downgraded to Public result"
        );
    }

    // 2. Tamper: strip service from ScalarDeclassify -> refused on reopen.
    {
        let mut tampered = base_module.clone();
        let mut stripped = false;
        'outer: for machine in &mut tampered.machines {
            for block in &mut machine.blocks {
                for op in &mut block.operations {
                    if let OperationKind::ScalarDeclassify {
                        ref mut service, ..
                    } = op.kind
                    {
                        *service = None;
                        stripped = true;
                        break 'outer;
                    }
                }
            }
        }
        assert!(stripped, "expected to find ScalarDeclassify operation");
        assert!(
            reencode_tampered_module(tampered).is_err(),
            "receiver must reject ScalarDeclassify with stripped Declassification service"
        );
    }

    // 3. Tamper: strip Declassification from published_service_ceiling -> refused on reopen.
    {
        let mut tampered = base_module.clone();
        let declass_id = tampered
            .core_declassification_service()
            .expect("Core Declassification service present")
            .id;
        let mut removed = false;
        for machine in &mut tampered.machines {
            if let Some(pos) = machine
                .contract
                .published_service_ceiling
                .iter()
                .position(|&sid| sid == declass_id)
            {
                machine.contract.published_service_ceiling.remove(pos);
                removed = true;
            }
        }
        assert!(
            removed,
            "expected Declassification in published_service_ceiling"
        );
        assert!(
            reencode_tampered_module(tampered).is_err(),
            "receiver must reject ScalarDeclassify when published_service_ceiling omits Declassification"
        );
    }

    // 4. Tamper: strip Declassification from root_service_reach -> refused on reopen.
    {
        let mut tampered = base_module.clone();
        let declass_id = tampered
            .core_declassification_service()
            .expect("Core Declassification service present")
            .id;
        let before = tampered.interfaces.root_service_reach.concrete.len();
        tampered
            .interfaces
            .root_service_reach
            .concrete
            .retain(|&sid| sid != declass_id);
        assert!(
            tampered.interfaces.root_service_reach.concrete.len() < before,
            "expected Declassification in root_service_reach"
        );
        assert!(
            reencode_tampered_module(tampered).is_err(),
            "receiver must reject module whose root_service_reach omits Declassification"
        );
    }

    // 5. Tamper: branch directly on a secret Boolean via Terminator::Conditional -> refused on reopen.
    {
        let mut tampered = base_module.clone();
        let mut injected = false;
        'outer: for machine in &mut tampered.machines {
            let Some(first_block_id) = machine.blocks.first().map(|b| b.id) else {
                continue;
            };
            for block in &mut machine.blocks {
                let secret_bool = block.operations.iter().find_map(|op| {
                    if let OperationResult::Scalar(decl) = &op.result
                        && decl.secrecy.is_secret()
                        && matches!(
                            decl.scalar_type,
                            semantic_vocabulary::ScalarType::UnsizedBoolean
                                | semantic_vocabulary::ScalarType::BooleanBits(_)
                        )
                    {
                        Some(decl.id)
                    } else {
                        None
                    }
                });
                if let Some(cond_id) = secret_bool {
                    block.terminator = Terminator::Conditional {
                        condition: cond_id,
                        when_true: terminal_psi::SlabItem::new(terminal_psi::SuccessorEdge {
                            edge: semantic_vocabulary::EdgeId::new(999).unwrap(),
                            target: first_block_id,
                            arguments: Vec::new().into(),
                            erased_arguments: Vec::new().into(),
                            erased_proof_arguments: Vec::new().into(),
                            structural_arguments: Vec::new().into(),
                            cleanup_actions: Vec::new().into(),
                        }),
                        when_false: terminal_psi::SlabItem::new(terminal_psi::SuccessorEdge {
                            edge: semantic_vocabulary::EdgeId::new(1000).unwrap(),
                            target: first_block_id,
                            arguments: Vec::new().into(),
                            erased_arguments: Vec::new().into(),
                            erased_proof_arguments: Vec::new().into(),
                            structural_arguments: Vec::new().into(),
                            cleanup_actions: Vec::new().into(),
                        }),
                    };
                    injected = true;
                    break 'outer;
                }
            }
        }
        assert!(injected, "expected to find secret Boolean in main");
        assert!(
            reencode_tampered_module(tampered).is_err(),
            "receiver must reject Terminator::Conditional branching on a secret Boolean"
        );
    }
}

#[test]
fn public_only_generic_specialization_stays_public_without_declassification() {
    let source = r#"
        machine mix<const S: |secret|::Secrecy>(
            left: |secret|::Classified<u64, S>,
            right: |secret|::Classified<u64, S>
        ) -> |secret|::Classified<u64, S> {
            transition S {
                |secret|::Secrecy::Public -> (left +% right) ^ 3u64,
                |secret|::Secrecy::Secret -> (left ^ right) +% 1u64
            }
        }

        public machine main(a: u64, b: u64) -> u64
            reaches none
        {
            mix(a, b)
        }
    "#;

    let all_opts = PsiOptimizationSelections::new(PsiOptimization::ALL).unwrap();
    let artifact = compile_secret_artifact(source, all_opts);
    let reopened = reopen_artifact(&artifact);
    assert!(
        !terminal_semantics::secret_flow::module_contains_secret(reopened.semantic_module()),
        "public-only specialization must contain zero secret values or operations"
    );
    assert_eq!(
        run_reopened_scalar(&artifact, &[u64_arg(10), u64_arg(20)]),
        u64_arg((10 + 20) ^ 3)
    );
}
