// Integration tests for `#30770`: core secret vocabulary, classified scalar typing,
// public-case normalization, generic Secrecy inference, static arm refinement,
// operator/cast/spoof checks, and fail-closed Stage 05 behavior before secret lowering.

use semantic_vocabulary::{PackageKeyIdentity, source_selections::ProductTarget};
use source_admission::{SourceOrigin, SourceResolutionStratum};
use source_compiler::compile_product::ProductSourceInputs;
use source_compiler::representations::source_inputs::SourceMap;
use source_compiler::representations::source_symbols::SourceScopedTopLevelBinding;
use source_compiler::{ParsedStageSources, StageSource, compile};
use source_provenance::DependencyScope;
use std::path::Path;
use std::sync::Arc;
use symbol_resolved_trees::side_table::ResolvedSyntaxProgram;
use symbol_resolved_trees_to_typed_trees::{TypedSyntaxProgram, type_resolved_syntax_program};
use syntax_trees_to_symbol_resolved_trees::{ResolutionOptions, resolve_side_table};
use typed_trees_to_prepared_typed_trees::prepare_syntax_side_table;

const SECRET_CORE: &str = include_str!("../../../../../source/library/core/secret.omg");
const INDEXING_CORE: &str =
    include_str!("../../../../../source/library/core/collections/indexing.omg");

fn build_secret_stage<'a>(source: &str) -> StageSource<'a> {
    let package = PackageKeyIdentity::from_digest([0x70; 32]).unwrap();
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

    StageSource {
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
            optimizations: Default::default(),
            proof_index_expansion_terms:
                lowered_program_to_checked_program::DEFAULT_PROOF_INDEX_EXPANSION_TERMS as u64,
            automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
        },
    }
}

fn type_with_secret(source: &str) -> TypedSyntaxProgram {
    let stage = build_secret_stage(source);
    let parsed = Arc::unwrap_or_clone(stage.parsed);
    let primary = parsed.roots[0];
    let request = parsed
        .into_side_table_request(primary)
        .expect("side table request builds cleanly");
    let resolved: ResolvedSyntaxProgram =
        resolve_side_table(request.resolution, ResolutionOptions::default());
    assert!(
        resolved.resolution_diagnostics().is_empty(),
        "unexpected Stage 02 resolution errors: {:?}",
        resolved.resolution_diagnostics()
    );
    type_resolved_syntax_program(resolved)
}

fn assert_types_clean(source: &str) -> TypedSyntaxProgram {
    let typed = type_with_secret(source);
    assert!(
        typed.refusals().is_empty(),
        "expected clean Stage 03 typing, got refusals: {:?}",
        typed.typing_diagnostics()
    );
    typed
}

fn assert_typing_refused(source: &str, expected_substring: &str) {
    let typed = type_with_secret(source);
    let diagnostics = typed.typing_diagnostics();
    assert!(
        !typed.refusals().is_empty(),
        "expected Stage 03 typing refusal containing `{expected_substring}`, but program typed cleanly"
    );
    assert!(
        diagnostics.iter().any(|diag| {
            diag.message
                .to_lowercase()
                .contains(&expected_substring.to_lowercase())
        }),
        "expected refusal mentioning `{expected_substring}`, got: {diagnostics:?}"
    );
}

#[test]
fn admitted_carriers_and_layout_parity() {
    let source = r#"
        data PlainBox { value: u32; flag: bool8; }
        data SecretBox { value: |secret|::Secret<u32>; flag: |secret|::Secret<bool8>; }

        machine check_carriers(
            byte_val: |secret|::Secret<u8>,
            signed_val: |secret|::Secret<i32>,
            wide_val: |secret|::Secret<u64>,
            flag8: |secret|::Secret<bool8>,
            flag1: |secret|::Secret<bool1>,
            truth: |secret|::Secret<bool>,
            plain_truth: bool
        ) -> |secret|::Secret<u64> {
            let widened: |secret|::Secret<u64> = byte_val as |secret|::Secret<u64>;
            let eq: |secret|::Secret<bool> = wide_val == widened;
            let landed_direct: |secret|::Secret<bool8> = wide_val == widened;
            let landed_cast: |secret|::Secret<bool8> = eq as |secret|::Secret<bool8>;
            let chosen: |secret|::Secret<u64> = |secret|::select(truth, wide_val, widened);
            let _f1: |secret|::Secret<bool1> = flag1;
            let _f8: |secret|::Secret<bool8> = flag8;
            let _ld: |secret|::Secret<bool8> = landed_direct;
            let _lc: |secret|::Secret<bool8> = landed_cast;
            let _s: |secret|::Secret<i32> = signed_val;
            let _pt: bool = plain_truth;
            chosen
        }

        public machine main() -> u64 {
            let s_plain: u64 = size_of::<u32>();
            let s_secret: u64 = size_of::<|secret|::Secret<u32>>();
            let a_plain: u64 = align_of::<u64>();
            let a_secret: u64 = align_of::<|secret|::Secret<u64>>();
            let b_plain: u64 = size_of::<PlainBox>();
            let b_secret: u64 = size_of::<SecretBox>();
            (s_secret - s_plain) + (a_secret - a_plain) + (b_secret - b_plain)
        }
    "#;
    let typed = assert_types_clean(source);
    let prepared = prepare_syntax_side_table(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
    );
    assert!(
        prepared.refusals().is_empty(),
        "unexpected Stage 04 refusals: {:?}",
        prepared.refusals()
    );
    // Verify exact Stage 04 layout parity: u32 == Secret<u32> (4), u64 == Secret<u64> (8),
    // PlainBox == SecretBox (8) with zero added tag, padding, or alignment overhead.
    let mut folded_queries = Vec::new();
    for slot in 0..typed.typed.expr_types.len() {
        if let Some(const_id) = prepared.expression_const_id(slot as u32)
            && let Some(prepared_source::side_table::PreparedConstValue::Uint(val)) =
                prepared.const_value(const_id)
        {
            folded_queries.push(val);
        }
    }
    assert!(
        folded_queries.contains(&4) && folded_queries.contains(&8),
        "expected folded size_of/align_of constants 4 and 8, got: {folded_queries:?}"
    );
    // Assert pair-by-pair parity on the 6 layout queries in `main`:
    // (size_of::<u32>(), size_of::<Secret<u32>>(), align_of::<u64>(), align_of::<Secret<u64>>(), size_of::<PlainBox>(), size_of::<SecretBox>()).
    let query_values: Vec<u64> = folded_queries
        .iter()
        .copied()
        .filter(|&v| v == 4 || v == 8)
        .collect();
    assert_eq!(
        query_values,
        vec![4, 4, 8, 8, 8, 8],
        "expected exact layout parity [4, 4, 8, 8, 8, 8] across plain and secret scalars/records"
    );
}

#[test]
fn rejects_stored_bool_nested_classification_and_non_scalar_carriers() {
    // Stored Secret<bool> and bool in fields, variants, arrays, slices, and size_of.
    assert_typing_refused(r#"data Bad { flag: |secret|::Secret<bool>; }"#, "bool");
    assert_typing_refused(r#"data Bad { flag: bool; }"#, "bool");
    assert_typing_refused(
        r#"data Bad { case Flag(flag: |secret|::Secret<bool>); }"#,
        "bool",
    );
    assert_typing_refused(
        r#"machine bad(arr: [|secret|::Secret<bool>; 4]) {}"#,
        "bool",
    );
    assert_typing_refused(
        r#"machine bad(slice: @[|secret|::Secret<bool>]) {}"#,
        "bool",
    );
    assert_typing_refused(
        r#"machine bad() -> u64 { size_of::<|secret|::Secret<bool>>() }"#,
        "bool",
    );

    // Nested classification (direct and through alias / generic).
    assert_typing_refused(
        r#"machine bad(x: |secret|::Secret<|secret|::Secret<u8>>) {}"#,
        "nest",
    );
    assert_typing_refused(
        r#"machine bad<const S: |secret|::Secrecy>(x: |secret|::Classified<|secret|::Secret<u8>, S>) {}"#,
        "nest",
    );
    assert_typing_refused(
        r#"
            data Wrap<T> = |secret|::Secret<T>;
            machine bad(x: Wrap<|secret|::Secret<u8>>) {}
        "#,
        "nest",
    );

    // Non-admitted carriers: records, floats, addresses, unbounded ints, domain-qualified scalars.
    assert_typing_refused(
        r#"
            data Pair [copy] { a: u32; b: u32; }
            machine bad(x: |secret|::Secret<Pair>) {}
        "#,
        "carrier",
    );
    assert_typing_refused(r#"machine bad(x: |secret|::Secret<f32>) {}"#, "carrier");
    assert_typing_refused(r#"machine bad(x: |secret|::Secret<address>) {}"#, "carrier");
}

#[test]
fn public_normalization_inference_ambiguity_and_static_arm_refinement() {
    // Public normalization, inferred and explicit calls, return-context inference, and static arm refinement.
    let valid = r#"
        machine mix<const S: |secret|::Secrecy>(
            left: |secret|::Classified<u32, S>,
            right: |secret|::Classified<u32, S>
        ) -> |secret|::Classified<u32, S> {
            let out: |secret|::Classified<u32, S> = match S {
                |secret|::Secrecy::Public -> left + right,
                |secret|::Secrecy::Secret -> (left ^ right) + 1u32
            };
            out
        }

        machine wildcard_refine<const S: |secret|::Secrecy>(
            value: |secret|::Classified<u32, S>
        ) -> u32 {
            transition S {
                |secret|::Secrecy::Secret -> 0u32,
                _ -> value / 2u32
            }
        }

        machine equality_refine<const S: |secret|::Secrecy>(
            value: |secret|::Classified<u32, S>
        ) -> u32 {
            transition S == |secret|::Secrecy::Public {
                true -> value / 2u32,
                false -> 0u32
            }
        }

        machine public_only<const S: |secret|::Secrecy>(
            value: |secret|::Classified<u32, S>
        ) -> u32
            requires S == |secret|::Secrecy::Public
        {
            value / 2u32
        }

        machine zero<const S: |secret|::Secrecy>() -> |secret|::Classified<u32, S> {
            0u32 as |secret|::Classified<u32, S>
        }

        machine callers(secret_a: |secret|::Secret<u32>, secret_b: |secret|::Secret<u32>) -> u32 {
            let norm: |secret|::Classified<u32, |secret|::Secrecy::Public> = 10u32;
            let plain_copy: u32 = norm;
            let pub_inferred: u32 = mix(plain_copy, 20u32);
            let pub_explicit: u32 = mix::<|secret|::Secrecy::Public>(1u32, 2u32);
            let _sec_inferred: |secret|::Secret<u32> = mix(secret_a, secret_b);
            let _sec_promoted: |secret|::Secret<u32> = mix(secret_a, 7u32 as |secret|::Secret<u32>);
            let _sec_explicit: |secret|::Secret<u32> = mix::<|secret|::Secrecy::Secret>(secret_a, 7u32 as |secret|::Secret<u32>);
            let z_pub: u32 = zero();
            let _z_sec: |secret|::Secret<u32> = zero();
            let w: u32 = wildcard_refine(12u32);
            let e: u32 = equality_refine(14u32);
            let p: u32 = public_only::<|secret|::Secrecy::Public>(16u32);
            pub_inferred + pub_explicit + z_pub + w + e + p
        }
    "#;
    assert_types_clean(valid);

    // Ambiguous modality refusal: neither arguments nor destination determine S.
    assert_typing_refused(
        r#"
            machine tag<const S: |secret|::Secrecy>() -> u32 { 1u32 }
            machine bad() -> u32 { tag() }
        "#,
        "secrecy",
    );

    // Checking all admitted arms without a concrete caller: secret arm cannot divide!
    assert_typing_refused(
        r#"
            machine uncalled<const S: |secret|::Secrecy>(
                value: |secret|::Classified<u32, S>
            ) -> |secret|::Classified<u32, S> {
                transition S {
                    |secret|::Secrecy::Public -> value / 2u32,
                    |secret|::Secrecy::Secret -> value / 2u32
                }
            }
        "#,
        "classified",
    );

    // Unrefined generic classified value cannot divide outside a Public arm.
    assert_typing_refused(
        r#"
            machine unrefined<const S: |secret|::Secrecy>(
                value: |secret|::Classified<u32, S>
            ) -> |secret|::Classified<u32, S> {
                value / 2u32
            }
        "#,
        "classified",
    );
}

#[test]
fn mixed_operands_shifts_select_casts_modalities_and_spoofed_names() {
    let valid = r#"
        machine ops(
            secret_a: |secret|::Secret<u32>,
            secret_b: |secret|::Secret<u32>,
            plain: u32,
            bytes: @[u8],
            arr: [u8; 4]
        ) -> |secret|::Secret<u32> {
            let m1: |secret|::Secret<u32> = secret_a + 1u32;
            let m2: |secret|::Secret<u32> = 1u32 + secret_b;
            let m3: |secret|::Secret<u32> = secret_a ^ plain;
            let sh: |secret|::Secret<u32> = m1 << 3u32;
            let cmp: |secret|::Secret<bool> = sh == m2;
            let sel_pub_vals: |secret|::Secret<u32> = |secret|::select(cmp, 10u32, 20u32);
            let promoted: |secret|::Secret<u32> = plain as |secret|::Secret<u32>;
            let _slice_view: @[|secret|::Secret<u8>] = bytes as @[|secret|::Secret<u8>];
            let _arr_view: [|secret|::Secret<u8>; 4] = arr as [|secret|::Secret<u8>; 4];
            (sel_pub_vals ^ m3) + promoted
        }

        machine promote_generic<const S1: |secret|::Secrecy, const S2: |secret|::Secrecy>(
            a: |secret|::Classified<u32, S1>,
            b: |secret|::Classified<u32, S2>
        ) -> |secret|::Secret<u32> {
            (a as |secret|::Secret<u32>) ^ (b as |secret|::Secret<u32>)
        }
    "#;
    assert_types_clean(valid);

    // Secret shift count rejected.
    assert_typing_refused(
        r#"machine bad(a: |secret|::Secret<u32>, s: |secret|::Secret<u32>) -> |secret|::Secret<u32> { a << s }"#,
        "shift",
    );

    // Division and remainder rejected on secret values.
    assert_typing_refused(
        r#"machine bad(a: |secret|::Secret<u32>) -> |secret|::Secret<u32> { a / 2u32 }"#,
        "classified",
    );
    assert_typing_refused(
        r#"machine bad(a: |secret|::Secret<u32>) -> |secret|::Secret<u32> { a % 2u32 }"#,
        "classified",
    );

    // Short-circuit && / || rejected on secret Booleans.
    assert_typing_refused(
        r#"machine bad(a: |secret|::Secret<bool>, b: |secret|::Secret<bool>) -> |secret|::Secret<bool> { a && b }"#,
        "classified",
    );

    // Runtime branching on classified subject rejected.
    assert_typing_refused(
        r#"
            machine bad(a: |secret|::Secret<u32>) -> u32 {
                transition a {
                    0u32 -> 1u32,
                    _ -> 2u32
                }
            }
        "#,
        "classified",
    );

    // Stripping secrecy via cast rejected.
    assert_typing_refused(
        r#"machine bad(a: |secret|::Secret<u32>) -> u32 { a as u32 }"#,
        "declassify",
    );
    assert_typing_refused(
        r#"machine bad(s: @[|secret|::Secret<u8>]) -> @[u8] { s as @[u8] }"#,
        "strip",
    );

    // Mutable public-to-secret borrow cast rejected.
    assert_typing_refused(
        r#"machine bad(p: @mutable u32) -> @mutable |secret|::Secret<u32> { p as @mutable |secret|::Secret<u32> }"#,
        "mutable",
    );

    // Unrelated generic modalities cannot mix without explicit promotion or refinement.
    assert_typing_refused(
        r#"
            machine bad<const S1: |secret|::Secrecy, const S2: |secret|::Secrecy>(
                a: |secret|::Classified<u32, S1>,
                b: |secret|::Classified<u32, S2>
            ) -> |secret|::Secret<u32> {
                (a ^ b) as |secret|::Secret<u32>
            }
        "#,
        "modalit",
    );

    // Spoofed user-defined Secrecy/Classified/Secret must NOT gain special classified semantics.
    let spoofed = r#"
        data Secrecy [copy] { case Public; case Secret; }
        data Classified<T, const S: Secrecy> [copy] { value: T; }
        data Secret<T> = Classified<T, Secrecy::Secret>;
        machine bad(x: Secret<u32>) -> u32 {
            // If spoofed Secret<u32> were normalized as core Classified, this would mix with u32;
            // instead it is an ordinary record and cannot add to u32.
            x + 1u32
        }
    "#;
    assert_typing_refused(spoofed, "operator");
}

#[test]
fn public_specialization_compiles_and_secret_execution_fails_closed() {
    // Public specialization of a generic Secrecy machine with a secret arm compiles cleanly
    // because the dead secret arm is pruned during specialization.
    let public_only = r#"
        machine mix<const S: |secret|::Secrecy>(
            left: |secret|::Classified<u32, S>,
            right: |secret|::Classified<u32, S>
        ) -> |secret|::Classified<u32, S> {
            transition S {
                |secret|::Secrecy::Public -> left ^ right,
                |secret|::Secrecy::Secret -> (left ^ right) ^ 1u32
            }
        }

        public machine main() -> u32 {
            let inferred: u32 = mix(10u32, 20u32);
            let explicit: u32 = mix::<|secret|::Secrecy::Public>(3u32, 4u32);
            inferred ^ explicit
        }
    "#;
    let stage = build_secret_stage(public_only);
    compile(stage, None).expect("public specialization compiles cleanly through checked Psi");

    // Live secret execution now lowers, checks through Stage 06 (#30771), and
    // serializes through Format 341 saved Psi (#30773) while keeping secrecy intact.
    let live_secret = r#"
        machine mix<const S: |secret|::Secrecy>(
            left: |secret|::Classified<u32, S>,
            right: |secret|::Classified<u32, S>
        ) -> |secret|::Classified<u32, S> {
            transition S {
                |secret|::Secrecy::Public -> left ^ right,
                |secret|::Secrecy::Secret -> (left ^ right) ^ 1u32
            }
        }

        public machine main(key: |secret|::Secret<u32>) -> |secret|::Secret<u32> {
            mix(key, 5u32 as |secret|::Secret<u32>)
        }
    "#;
    let stage = build_secret_stage(live_secret);
    let published = compile(stage, None)
        .expect("live secret execution compiles and publishes through Format 341 saved Psi");
    let round_tripped =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&published.to_bytes())
            .expect("Format 341 secret artifact reopens cleanly without source");
    assert_eq!(round_tripped.to_bytes(), published.to_bytes());
    assert!(
        round_tripped
            .semantic_module()
            .machines
            .iter()
            .any(|machine| {
                machine
                    .contract
                    .parameters
                    .iter()
                    .any(|param| param.secrecy.is_secret())
                    && machine
                        .contract
                        .result
                        .scalar_ref()
                        .is_some_and(|result| result.secrecy.is_secret())
            }),
        "saved Psi must retain Secret classification on main's parameter and return value"
    );
}
