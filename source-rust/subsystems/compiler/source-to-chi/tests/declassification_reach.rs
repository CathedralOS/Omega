// Integration tests for `#30772`: `Declassification` service reach propagation,
// single-owner Core identity, static callback substitution, spoofed user trait
// rejection, and opaque boundary secrecy/release contracts.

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
use semantic_vocabulary::PackageKeyIdentity;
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
use terminal_psi::{OperationKind, TerminalModule};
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
const UNSAFE_CORE: &str = include_str!("../../../../../source/library/core/memory/unsafe.omg");
const INDEXING_CORE: &str =
    include_str!("../../../../../source/library/core/collections/indexing.omg");

fn lower_with_secret(source: &str) -> Result<Elaboration, Vec<String>> {
    let package = PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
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
    let unsafe_id = files
        .add_checked_instance(
            Path::new("core/memory/unsafe.omg").to_path_buf(),
            UNSAFE_CORE,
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
        vec![root, secret_id, unsafe_id, indexing_id],
        vec![
            SourceScopedTopLevelBinding::file_import(root, secret_id, "secret"),
            SourceScopedTopLevelBinding::file_import(root, unsafe_id, "raw"),
        ],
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

fn check_with_secret(body: &str) -> Result<TerminalModule, Vec<String>> {
    let lowered = lower_with_secret(body)?;
    check_module_with_selections(lowered, PsiOptimizationSelections::default())
}

fn assert_checks_clean(body: &str) -> TerminalModule {
    check_with_secret(body).expect("program should pass Stage 06 checking")
}

fn assert_rejected(body: &str, context: &str) -> Vec<String> {
    match check_with_secret(body) {
        Ok(_) => panic!("expected rejection for: {context}"),
        Err(errors) => {
            assert!(
                !errors.is_empty(),
                "expected at least one diagnostic for: {context}"
            );
            errors
        }
    }
}

fn machine_by_suffix<'a>(
    module: &'a TerminalModule,
    suffix: &str,
) -> &'a terminal_psi::TerminalMachine {
    module
        .machines
        .iter()
        .find(|machine| {
            machine.contract.declaration.as_ref().is_some_and(|decl| {
                module
                    .identities
                    .text(decl.callable)
                    .is_some_and(|text| text.contains(suffix))
            })
        })
        .unwrap_or_else(|| panic!("missing machine matching `{suffix}`"))
}

#[test]
fn declassification_reach_inferred_allowed_retained_before_folding_and_absent_from_secret_ops() {
    // 1. Ordinary secret processing contributes NO Declassification reach and passes `reaches none`.
    let pure_secret = assert_checks_clean(
        r#"
            public machine secret_only(
                a: |secret|::Secret<u32>,
                b: |secret|::Secret<u32>,
                plain_slice: @[u8],
                plain_arr: [u8; 4]
            ) -> |secret|::Secret<u32>
                reaches none
                requires plain_slice.length == 4u64
            {
                let eq: |secret|::Secret<bool> = a == b;
                let picked: |secret|::Secret<u32> = |secret|::select(eq, a +% b, a ^ b);
                let sec_slice: @[|secret|::Secret<u8>] = plain_slice as @[|secret|::Secret<u8>];
                let sec_arr: [|secret|::Secret<u8>; 4] = plain_arr as [|secret|::Secret<u8>; 4];
                let byte_mix: |secret|::Secret<u8> = sec_slice[0u64] ^ sec_arr[3u64];
                picked ^ (byte_mix as |secret|::Secret<u32>)
            }
        "#,
    );
    let pure_machine = machine_by_suffix(&pure_secret, "secret_only");
    assert!(
        pure_machine.published_service_ceiling.is_empty(),
        "ordinary secret processing must contribute zero service reach, got {:?}",
        pure_machine.published_service_ceiling
    );

    // 2. Direct declassify infers authentic Core Declassification reach and passes under explicit ceiling.
    let releasing = assert_checks_clean(
        r#"
            machine inferred_release(x: |secret|::Secret<u32>) -> u32 {
                |secret|::declassify(x)
            }

            public machine explicit_release(x: |secret|::Secret<u32>) -> u32
                reaches |secret|::Declassification
            {
                inferred_release(x)
            }
        "#,
    );
    let declass_svc = releasing
        .core_declassification_service()
        .expect("module with declassify must install authentic Core Declassification service");
    for name in ["inferred_release", "explicit_release"] {
        let machine = machine_by_suffix(&releasing, name);
        assert!(
            machine.published_service_ceiling.contains(&declass_svc.id),
            "{name} must publish authentic Core Declassification reach"
        );
    }

    // 3. Direct declassify under `reaches none` MUST be refused.
    assert_rejected(
        r#"
            public machine bad(x: |secret|::Secret<u32>) -> u32
                reaches none
            {
                |secret|::declassify(x)
            }
        "#,
        "direct declassify under reaches none",
    );

    // 4. Release effect is retained even on a constant-known classified operand or unused result,
    // both with default and with full Psi optimization selections.
    let const_source = r#"
            public machine bad_const() -> u32
                reaches none
            {
                let c: |secret|::Secret<u32> = 7u32 as |secret|::Secret<u32>;
                |secret|::declassify(c)
            }
        "#;
    assert_rejected(
        const_source,
        "declassify of constant-classified value under reaches none",
    );
    let all_opts = PsiOptimizationSelections::new(optimization::PsiOptimization::ALL).unwrap();
    let const_lowered = lower_with_secret(const_source).expect("const declassify lowers");
    assert!(
        check_module_with_selections(const_lowered, all_opts.clone()).is_err(),
        "full optimization must still refuse declassify of constant-classified value under reaches none"
    );

    let unused_source = r#"
            public machine bad_unused(x: |secret|::Secret<u32>) -> u32
                reaches none
            {
                let _dropped: u32 = |secret|::declassify(x);
                0u32
            }
        "#;
    assert_rejected(unused_source, "unused declassify result under reaches none");
    let unused_lowered = lower_with_secret(unused_source).expect("unused declassify lowers");
    assert!(
        check_module_with_selections(unused_lowered, all_opts).is_err(),
        "full optimization must still refuse unused declassify result under reaches none"
    );
}

#[test]
fn transitive_helpers_static_callbacks_substitution_and_spoofed_user_trait() {
    // 1. Transitive reach through hidden private helper.
    let transitive = assert_checks_clean(
        r#"
            machine hidden_leaf(x: |secret|::Secret<u32>) -> u32 {
                |secret|::declassify(x)
            }

            machine middle_helper(x: |secret|::Secret<u32>) -> u32 {
                hidden_leaf(x)
            }

            public machine entry(x: |secret|::Secret<u32>) -> u32
                reaches |secret|::Declassification
            {
                middle_helper(x)
            }
        "#,
    );
    let declass_id = transitive
        .core_declassification_service()
        .expect("Core Declassification present")
        .id;
    assert!(
        machine_by_suffix(&transitive, "middle_helper")
            .published_service_ceiling
            .contains(&declass_id)
    );

    // Transitive helper rejected under `reaches none`.
    assert_rejected(
        r#"
            machine hidden_leaf(x: |secret|::Secret<u32>) -> u32 {
                |secret|::declassify(x)
            }

            public machine entry(x: |secret|::Secret<u32>) -> u32
                reaches none
            {
                hidden_leaf(x)
            }
        "#,
        "hidden helper declassify called under reaches none",
    );

    // 2. Static callback substitution: pure callback passes `reaches none`, releasing callback requires `Declassification`.
    let callback_ok = assert_checks_clean(
        r#"
            data SecretReveal = machine(value: |secret|::Secret<u32>) -> u32 reaches |secret|::Declassification;
            data SecretMix = machine(value: |secret|::Secret<u32>) -> |secret|::Secret<u32> reaches none;

            machine apply_reveal<const Selected: SecretReveal>(
                value: |secret|::Secret<u32>
            ) -> u32
                reaches |secret|::Declassification
            {
                Selected(value)
            }

            machine apply_mix<const Selected: SecretMix>(
                value: |secret|::Secret<u32>
            ) -> |secret|::Secret<u32>
                reaches none
            {
                Selected(value)
            }

            machine do_reveal(value: |secret|::Secret<u32>) -> u32
                reaches |secret|::Declassification
            {
                |secret|::declassify(value)
            }

            machine do_mix(value: |secret|::Secret<u32>) -> |secret|::Secret<u32>
                reaches none
            {
                value ^ (1u32 as |secret|::Secret<u32>)
            }

            public machine pure_caller(value: |secret|::Secret<u32>) -> |secret|::Secret<u32>
                reaches none
            {
                apply_mix::<do_mix>(value)
            }

            public machine releasing_caller(value: |secret|::Secret<u32>) -> u32
                reaches |secret|::Declassification
            {
                apply_reveal::<do_reveal>(value)
            }
        "#,
    );
    assert!(
        machine_by_suffix(&callback_ok, "pure_caller")
            .published_service_ceiling
            .is_empty()
    );

    // Passing a declassifying machine into a `reaches none` static callback slot MUST be rejected.
    assert_rejected(
        r#"
            data PureCallback = machine(value: |secret|::Secret<u32>) -> u32 reaches none;

            machine apply<const Selected: PureCallback>(
                value: |secret|::Secret<u32>
            ) -> u32
                reaches none
            {
                Selected(value)
            }

            machine leaky(value: |secret|::Secret<u32>) -> u32 {
                |secret|::declassify(value)
            }

            public machine main(value: |secret|::Secret<u32>) -> u32
                reaches none
            {
                apply::<leaky>(value)
            }
        "#,
        "passing declassifying machine to reaches-none static callback",
    );

    // Calling a releasing static-callback wrapper under `reaches none` MUST be rejected.
    assert_rejected(
        r#"
            data SecretReveal = machine(value: |secret|::Secret<u32>) -> u32 reaches |secret|::Declassification;

            machine apply_reveal<const Selected: SecretReveal>(
                value: |secret|::Secret<u32>
            ) -> u32
                reaches |secret|::Declassification
            {
                Selected(value)
            }

            machine do_reveal(value: |secret|::Secret<u32>) -> u32
                reaches |secret|::Declassification
            {
                |secret|::declassify(value)
            }

            public machine bad_caller(value: |secret|::Secret<u32>) -> u32
                reaches none
            {
                apply_reveal::<do_reveal>(value)
            }
        "#,
        "calling releasing static callback wrapper under reaches none",
    );

    // 3. Same-named user `trait Declassification` MUST NOT satisfy Core Declassification reach.
    assert_rejected(
        r#"
            public boundary trait Declassification {}

            public machine spoofed(x: |secret|::Secret<u32>) -> u32
                reaches Declassification
            {
                |secret|::declassify(x)
            }
        "#,
        "same-named user boundary trait Declassification spoofing Core Declassification",
    );

    // 4. Tampered lowered Psi: missing service on ScalarDeclassify MUST be refused by Stage 06.
    let mut tampered = lower_with_secret(
        r#"
            public machine main(x: |secret|::Secret<u32>) -> u32
                reaches |secret|::Declassification
            {
                |secret|::declassify(x)
            }
        "#,
    )
    .expect("base declassify lowers");
    for machine in &mut tampered.module.machines {
        for block in &mut machine.blocks {
            for op in &mut block.operations {
                if let OperationKind::ScalarDeclassify {
                    ref mut service, ..
                } = op.kind
                {
                    *service = None;
                }
            }
        }
    }
    let err = check_module_with_selections(tampered, PsiOptimizationSelections::default())
        .expect_err("Stage 06 must refuse ScalarDeclassify with service: None");
    assert!(!err.is_empty());
}

#[test]
fn opaque_boundary_contracts_preserve_secrets_require_release_and_block_laundering() {
    // 1. Secret-preserving opaque boundary needs NO Declassification reach; releasing opaque boundary
    // requires Declassification and preserves ForeignCodeExecution reach independently.
    let valid = assert_checks_clean(
        r#"

            public boundary trait SecretVault {
                machine mix_secret(
                    left: |secret|::Secret<u32>,
                    right: |secret|::Secret<u32>
                ) -> |secret|::Secret<u32>
                    reaches |raw|::ForeignCodeExecution;

                machine copy_secret_slice(
                    src: @[|secret|::Secret<u8>],
                    dst: @mutable [|secret|::Secret<u8>]
                )
                    reaches none
                    requires src.length == dst.length;

                machine release_tag(
                    tag: |secret|::Secret<u32>
                ) -> u32
                    reaches |secret|::Declassification + |raw|::ForeignCodeExecution;

                machine write_public_digest(
                    src: @[|secret|::Secret<u8>],
                    out: @mutable u8
                )
                    reaches |secret|::Declassification;
            }

            public machine use_preserving(
                a: |secret|::Secret<u32>,
                b: |secret|::Secret<u32>,
                src: @[|secret|::Secret<u8>],
                dst: @mutable [|secret|::Secret<u8>]
            ) -> |secret|::Secret<u32>
                reaches SecretVault + |raw|::ForeignCodeExecution
                requires src.length == dst.length
            {
                SecretVault::copy_secret_slice(src, dst);
                SecretVault::mix_secret(a, b)
            }

            public machine use_releasing(
                a: |secret|::Secret<u32>,
                src: @[|secret|::Secret<u8>],
                out: @mutable u8
            ) -> u32
                reaches SecretVault + |secret|::Declassification + |raw|::ForeignCodeExecution
            {
                SecretVault::write_public_digest(src, out);
                SecretVault::release_tag(a)
            }
        "#,
    );
    let declass_id = valid
        .core_declassification_service()
        .expect("Core Declassification installed")
        .id;
    let preserving_machine = machine_by_suffix(&valid, "use_preserving");
    assert!(
        !preserving_machine
            .published_service_ceiling
            .contains(&declass_id),
        "secret-preserving opaque boundary must not require Declassification"
    );
    let releasing_machine = machine_by_suffix(&valid, "use_releasing");
    assert!(
        releasing_machine
            .published_service_ceiling
            .contains(&declass_id),
        "releasing opaque boundary caller must retain Declassification"
    );

    // 2. Opaque boundary taking Secret and returning public u32 WITHOUT Declassification reach MUST fail.
    assert_rejected(
        r#"
            public boundary trait BadOracle {
                machine leak_ret(x: |secret|::Secret<u32>) -> u32 reaches none;
            }
            public machine main(x: |secret|::Secret<u32>) -> u32 reaches BadOracle {
                BadOracle::leak_ret(x)
            }
        "#,
        "opaque boundary returning public scalar from secret input without Declassification",
    );

    // 3. Opaque boundary taking Secret and mutating public @mutable u8 WITHOUT Declassification reach MUST fail.
    assert_rejected(
        r#"
            public boundary trait BadOracle {
                machine leak_write(src: @[|secret|::Secret<u8>], out: @mutable u8) reaches none;
            }
            public machine main(src: @[|secret|::Secret<u8>], out: @mutable u8) reaches BadOracle {
                BadOracle::leak_write(src, out);
            }
        "#,
        "opaque boundary writing public mutable borrow from secret input without Declassification",
    );

    // 4. Spoofed user `Declassification` trait on releasing opaque boundary MUST fail.
    assert_rejected(
        r#"
            public boundary trait Declassification {}
            public boundary trait BadOracle {
                machine leak_ret(x: |secret|::Secret<u32>) -> u32 reaches Declassification;
            }
            public machine main(x: |secret|::Secret<u32>) -> u32 reaches BadOracle + Declassification {
                BadOracle::leak_ret(x)
            }
        "#,
        "opaque boundary citing user-defined Declassification trait",
    );

    // 5. Missing contract: passing a Secret value into a public-typed opaque boundary MUST fail.
    assert_rejected(
        r#"
            public boundary trait PublicOracle {
                machine hash(x: u32) -> u32 reaches none;
            }
            public machine main(x: |secret|::Secret<u32>) -> u32 reaches PublicOracle {
                PublicOracle::hash(x)
            }
        "#,
        "passing secret scalar to public opaque boundary",
    );

    // 6. Anti-laundering wrappers: cannot drop Declassification OR ForeignCodeExecution independently.
    let drop_declass_err = assert_rejected(
        r#"
            public boundary trait SecretVault {
                machine release_tag(tag: |secret|::Secret<u32>) -> u32
                    reaches |secret|::Declassification + |raw|::ForeignCodeExecution;
            }
            public machine launder_drop_declass(a: |secret|::Secret<u32>) -> u32
                reaches SecretVault + |raw|::ForeignCodeExecution
            {
                SecretVault::release_tag(a)
            }
        "#,
        "wrapper dropping Declassification reach from opaque releasing boundary",
    );
    assert!(
        drop_declass_err
            .iter()
            .any(|msg| msg.contains("Declassification") || msg.contains("service")),
        "expected Declassification ceiling diagnostic, got: {drop_declass_err:?}"
    );
    let drop_foreign_err = assert_rejected(
        r#"
            public boundary trait SecretVault {
                machine release_tag(tag: |secret|::Secret<u32>) -> u32
                    reaches |secret|::Declassification + |raw|::ForeignCodeExecution;
            }
            public machine launder_drop_foreign(a: |secret|::Secret<u32>) -> u32
                reaches SecretVault + |secret|::Declassification
            {
                SecretVault::release_tag(a)
            }
        "#,
        "wrapper dropping ForeignCodeExecution reach from opaque releasing boundary",
    );
    assert!(
        drop_foreign_err
            .iter()
            .any(|msg| msg.contains("ForeignCodeExecution") || msg.contains("service")),
        "expected ForeignCodeExecution ceiling diagnostic, got: {drop_foreign_err:?}"
    );

    // 7. Tampered BoundaryMachineDeclaration with `declaration: None` (missing admitted contract) MUST fail.
    let mut missing_contract = lower_with_secret(
        r#"
            public boundary trait SecretVault {
                machine mix(a: |secret|::Secret<u32>) -> |secret|::Secret<u32> reaches none;
            }
            public machine main(a: |secret|::Secret<u32>) -> |secret|::Secret<u32> reaches SecretVault {
                SecretVault::mix(a)
            }
        "#,
    )
    .expect("base secret boundary lowers");
    for boundary in &mut missing_contract.module.interfaces.boundary_machines {
        boundary.declaration = None;
    }
    let err = check_module_with_selections(missing_contract, PsiOptimizationSelections::default())
        .expect_err("Stage 06 must refuse secret BoundaryCall with missing admitted declaration");
    assert!(!err.is_empty());
}
