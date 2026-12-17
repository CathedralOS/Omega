//! Exercise the public source compilation boundary with independently acquired inputs.
use declaration_scope::ProductDeclarationScope;
use semantic_vocabulary::{PackageKeyIdentity, source_selections::ProductTarget};
use source_admission::{RetainedDeclaration, SourceOrigin, SourceResolutionStratum};
use source_compiler::compile_product::ProductSourceInputs;
use source_compiler::representations::declaration_selection::{
    DescribedProductEntry, ProductEntryBinding, RootBindingSelection,
};
use source_compiler::representations::source_inputs::SourceMap;
use source_compiler::representations::source_symbols::SourceScopedTopLevelBinding;
use source_compiler::{StageSource, compile};
use source_provenance::DependencyScope;
use source_text::{SourceId, SourceSpan, Span};
use std::path::Path;
use std::sync::Arc;

fn capture_file(
    files: &mut SourceMap,
    owner: &str,
    identity: PackageKeyIdentity,
    name: &str,
    text: &str,
) -> SourceId {
    files
        .add_checked_instance(
            Path::new(owner).join(name),
            text,
            owner.into(),
            Some(identity),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id
}

fn captured(package: PackageKeyIdentity, text: &str) -> (SourceMap, SourceId) {
    let mut files = SourceMap::default();
    let id = capture_file(&mut files, "product", package, "main.omg", text);
    (files, id)
}

fn product_raw<'a>(
    files: SourceMap,
    root: SourceId,
    package: PackageKeyIdentity,
    selections: &'a [ProductEntryBinding],
) -> Result<StageSource<'a>, Vec<diagnostics::Diagnostic>> {
    Ok(StageSource {
        parsed: Box::new(source_compiler::ParsedStageSources::parse(
            Arc::new(files),
            vec![root],
            vec![],
        )?),
        product: ProductSourceInputs {
            reach_policy: Default::default(),
            build_accounting: None,
            declaration_scope: None,
            build_host: ProductTarget::LinuxX86_64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: Some(package),
            root_binding_requests: selections,
            policy: Default::default(),
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations: Default::default(),
            proof_index_expansion_terms:
                lowered_program_to_checked_program::DEFAULT_PROOF_INDEX_EXPANSION_TERMS as u64,
            automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
        },
    })
}

fn product<'a>(
    mut files: SourceMap,
    root: SourceId,
    package: PackageKeyIdentity,
    selections: &'a [ProductEntryBinding],
) -> Result<StageSource<'a>, Vec<diagnostics::Diagnostic>> {
    let mut roots = vec![root];
    if !files
        .files()
        .any(|file| file.path.ends_with("indexing/indexing.omg"))
    {
        const INDEXING: &str =
            include_str!("../../../../../source/library/core/collections/indexing.omg");
        let id = files
            .add_checked_instance(
                Path::new("core/collections/indexing.omg").to_path_buf(),
                INDEXING,
                "core".into(),
                None,
                SourceOrigin::Toolchain,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        roots.push(id);
    }
    Ok(StageSource {
        parsed: Box::new(source_compiler::ParsedStageSources::parse(
            Arc::new(files),
            roots,
            vec![],
        )?),
        product: ProductSourceInputs {
            reach_policy: Default::default(),
            build_accounting: None,
            declaration_scope: None,
            build_host: ProductTarget::LinuxX86_64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: Some(package),
            root_binding_requests: selections,
            policy: Default::default(),
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations: Default::default(),
            proof_index_expansion_terms:
                lowered_program_to_checked_program::DEFAULT_PROOF_INDEX_EXPANSION_TERMS as u64,
            automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
        },
    })
}

#[test]
fn a_mutable_callee_must_establish_the_result_promised_by_its_witness() {
    let package = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
    let source = "public data Pair { first: u8; second: u8; }
        trait Fill { machine fill(pair: @mutable Pair) -> u8 ensures result == 2u8; }
        public machine update(pair: @mutable Pair) -> u8 ensures result == VALUE {
            $pair = Pair { first: 1u8, second: 2u8 };
            VALUE
        }
        Impl satisfies Fill {
            machine fill(pair: @mutable Pair) -> u8 { update(@mutable $pair) }
        }
        machine main() {}";
    let build = |value| {
        let (files, root) = captured(package, &source.replace("VALUE", value));
        compile(product(files, root, package, &[]).unwrap(), None)
    };
    build("2u8").expect("the helper establishes the conformance guarantee");
    let errors = build("1u8").expect_err("the helper proves a different result");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("guarantee") || error.message.contains("ensures")),
        "{errors:?}"
    );
}

#[test]
fn a_witness_reuses_only_a_helper_that_establishes_its_field_write() {
    let package = PackageKeyIdentity::from_digest([0x62; 32]).unwrap();
    let source = "public data Pair { first: u8; second: u8; }
        trait Fill { machine fill(pair: @mutable Pair) -> u8 ensures result == PROMISE; }
        public machine update(pair: @mutable Pair) -> u8 ensures result == 7u8 {
            ASSIGNMENT
            pair.first
        }
        Impl satisfies Fill {
            machine fill(pair: @mutable Pair) -> u8 { update(@mutable $pair) }
        }
        machine main() {}";
    for (assignment, promise, establishes) in [
        ("pair.first = 7u8;", "7u8", true),
        ("pair.second = 7u8;", "7u8", false),
        ("", "7u8", false),
        ("pair.first = 7u8;", "8u8", false),
    ] {
        let source = source
            .replace("ASSIGNMENT", assignment)
            .replace("PROMISE", promise);
        let (files, root) = captured(package, &source);
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if establishes {
            result.expect("the helper writes the field it returns");
        } else {
            let errors = result.expect_err("the helper must establish its postcondition");
            assert!(
                errors
                    .iter()
                    .any(|error| error.message.contains("guarantee")
                        || error.message.contains("ensures")),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn importing_a_constrained_trait_only_needs_the_clients_dependency_edge() {
    let client = PackageKeyIdentity::from_digest([0x66; 32]).unwrap();
    let library = PackageKeyIdentity::from_digest([0x67; 32]).unwrap();
    let (mut files, root) = captured(
        client,
        "
        public boundary trait Leaf: |policy|::Planned<Simple> {
            machine ping() reaches none;
        }
        public Simple satisfies |policy|::Policy { machine description() -> u32 { 0 } }",
    );
    let policy = capture_file(
        &mut files,
        "contracts",
        library,
        "policy.omg",
        "
        public trait Policy { machine description() -> u32; }
        public trait Planned<const P: Policy> {}",
    );
    for direct in [true, false] {
        let mut stage = product(files.clone(), root, client, &[]).unwrap();
        stage.parsed.roots.push(policy);
        stage
            .parsed
            .imports
            .push(SourceScopedTopLevelBinding::file_import(
                root, policy, "policy",
            ));
        stage.product.declaration_scope =
            Some(Arc::new(ProductDeclarationScope::from_direct_dependencies(
                &[client, library],
                direct.then_some((client, library)),
            )));
        let result = compile(stage, None);
        if direct {
            result.expect("the client supplied its policy implementation");
        } else {
            let errors =
                result.expect_err("selecting the library's declarations needs a direct edge");
            assert!(
                errors
                    .iter()
                    .any(|error| error.message.contains("direct dependency")),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn an_entryless_checked_product_publishes_reopenable_psi() {
    let package = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
    let (files, root) = captured(
        package,
        "const VALUE: u32 = value();
        machine value() -> u32 { 17 }
        machine main() -> u32 { VALUE }",
    );
    let program = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    let bytes = program.to_bytes();
    let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(reopened.to_bytes(), bytes);
}

#[test]
fn side_table_stage_source_publishes_reopenable_psi_without_typed_trees() {
    let package = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
    let (files, root) = captured(
        package,
        "const VALUE: u32 = 17;
        machine main() -> u32 reaches none { VALUE }",
    );
    let parsed =
        source_compiler::ParsedStageSources::parse(Arc::new(files), vec![root], Vec::new())
            .expect("stage source parses");
    let request = parsed
        .into_side_table_request(root)
        .expect("stage source converts to side-table request");
    let program = source_compiler::publish_syntax_via_side_tables(request)
        .expect("side-table pipeline publishes portable Psi without TypedTrees");
    let bytes = program
        .artifact()
        .expect("portable Psi artifact")
        .to_bytes();
    let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(reopened.to_bytes(), bytes);

    // Negative twin: unproved postcondition must fail closed through the side-table path.
    let (bad_files, bad_root) = captured(
        package,
        "machine main(x: u32) -> u32 ensures result > 10 reaches none { x }",
    );
    let bad_parsed =
        source_compiler::ParsedStageSources::parse(Arc::new(bad_files), vec![bad_root], Vec::new())
            .expect("negative stage source parses");
    let bad_request = bad_parsed
        .into_side_table_request(bad_root)
        .expect("negative stage source converts to side-table request");
    assert!(
        source_compiler::publish_syntax_via_side_tables(bad_request).is_err(),
        "unproved postcondition must be refused on the side-table path"
    );
}

#[test]
fn a_mutably_borrowed_generic_value_can_cross_an_unchanged_call() {
    let package = PackageKeyIdentity::from_digest([0x74; 32]).unwrap();
    let source = "data Item { field: i32; }
        machine inner<T>(value: @mutable T) {}
        public machine outer<T>(value: @mutable T) { inner::<T>(value); }
        public machine observed() -> i32 {
            mutable item: Item = Item { field: 42 };
            outer::<Item>(@mutable item);
            item.field
        }";
    let (files, root) = captured(package, source);
    let program = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    let bytes = program.to_bytes();
    let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(reopened.to_bytes(), bytes);
}

#[test]
fn a_generic_call_can_lend_an_endpoint_through_a_stored_reference() {
    let package = PackageKeyIdentity::from_digest([0x74; 32]).unwrap();
    let source = "
        data Holder<'slot, T> { endpoint: @'slot T; }
        machine inspect<T>(endpoint: @T) {}
        machine relay<'slot, T>(holder: Holder<'slot, T>) { inspect::<T>(holder.endpoint); }
        public machine observed() -> u32 {
            let value: u32 = 73;
            relay::<u32>(Holder { endpoint: @value });
            value
        }";
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();
}

#[test]
fn a_recursive_view_must_reborrow_its_last_live_carrier() {
    let package = PackageKeyIdentity::from_digest([0x78; 32]).unwrap();
    let narrowing = r#"
        public machine fill(items: @mutable [i32])
        terminates by items -> Slice::Length {
            transition items.length > 0 {
                true -> head(items),
                _ -> done()
            }
            machine head(items: @mutable [i32]) requires items.length > 0 {
                items[0] = 42;
                fill(@mutable items[1..])
            }
            machine done() {}
        }"#;
    let (files, root) = captured(package, narrowing);
    let artifact = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    let bytes = artifact.to_bytes();
    let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(reopened.to_bytes(), bytes);

    let independent = r#"
        public machine walk(source: @mutable [i32], prior: @mutable [i32]) terminates? {
            transition source.length > 0 && prior.length > 0 {
                true -> step(source, prior),
                _ -> done()
            }
            machine step(source: @mutable [i32], prior: @mutable [i32])
            requires source.length > 0 && prior.length > 0 terminates? {
                let next: @mutable [i32] = @mutable source[..];
                prior[0] = 7;
                walk(source, next)
            }
            machine done() {}
        }"#;
    let (files, root) = captured(package, independent);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("reference formation overlaps another activation")),
        "{errors:?}"
    );
}

#[test]
fn a_shared_slice_can_supply_a_later_argument_after_forming_its_tail() {
    let package = PackageKeyIdentity::from_digest([0x79; 32]).unwrap();
    let source = r#"
        public machine sum(items: @[u64], acc: u64) -> u64
        terminates by items -> Slice::Length {
            transition items.length > 0 {
                true -> sum(items[1..], acc +% items[0]),
                _ -> (acc)
            }
        }"#;
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();
}

#[test]
fn a_copied_record_does_not_keep_its_slice_cursor_live() {
    let package = PackageKeyIdentity::from_digest([0x78; 32]).unwrap();
    let source = r#"
        data Row [copy] { value: u64; }
        machine total(rows: @[Row], sum: u64) -> u64
        terminates by rows -> Slice::Length {
            transition rows.length > 0 { true -> head(rows, sum), _ -> (sum) }
            machine head(rows: @[Row], sum: u64) -> u64 requires rows.length > 0 {
                let row: Row = rows[0];
                transition { _ -> total(@rows[1..], sum +% row.value) }
            }
        }
        public machine main() crashes? Trap {
            let rows: [Row; 3] = [Row { value: 4 }, Row { value: 5 }, Row { value: 6 }];
            let sum: u64 = total(@rows[..], 0u64);
            transition sum == 15 { true -> done(), _ -> wrong() }
            machine done() {}
            machine wrong() crashes Trap { crash Trap; }
        }"#;
    let (files, root) = captured(package, source);
    let artifact = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    let bytes = artifact.to_bytes();
    assert_eq!(
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
            .unwrap()
            .to_bytes(),
        bytes,
    );
}

#[test]
fn loop_specializations_publish_the_reach_of_their_emitted_calls() {
    let package = PackageKeyIdentity::from_digest([0xa6; 32]).unwrap();
    let source = r#"
        boundary trait Signal { machine touch() reaches Signal; }
        trait Step { machine apply(); }
        machine selected() satisfies Step::apply reaches Signal {}
        machine ordinary() reaches Signal {}
        machine walk<const F: Step::apply>(items: @[u8])
        terminates by items -> Slice::Length {
            transition items.length > 0 { true -> head(items), _ -> done() }
            machine head(items: @[u8]) requires items.length > 0 {
                ORDINARY
                F();
                walk::<F>(@items[1..])
            }
            machine done() {}
        }
        machine main() { let input: [u8; 2] = [1, 2]; walk::<selected>(@input[..]); }"#;

    for (ordinary_call, fixed_services) in [("", 0), ("ordinary();", 1)] {
        let text = source.replace("ORDINARY", ordinary_call);
        let (files, root) = captured(package, &text);
        let artifact = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
        let bytes = artifact.to_bytes();
        let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
        let applications: Vec<_> = reopened
            .semantic_module()
            .machines
            .iter()
            .filter_map(|machine| machine.closed_reach_application.as_ref())
            .filter(|application| !application.calls.is_empty())
            .collect();
        assert!(
            !applications.is_empty(),
            "the selected call must survive loop lowering"
        );
        for application in applications {
            assert_eq!(application.reach_dependency.parameters, vec![0]);
            assert_eq!(application.reach_dependency.concrete.len(), fixed_services);
        }
    }
}

#[test]
fn the_core_iterator_instantiates_its_callback_borrow_for_each_element() {
    let package = PackageKeyIdentity::from_digest([0x7a; 32]).unwrap();
    let source = concat!(
        include_str!("../../../../../source/library/core/collections/iteration.omg"),
        "\ndata Cell requires value >= 0 { value: i32; }
        machine clear(item: @mutable Cell) satisfies ElementStep<Cell>::apply { item.value = 0; }
        machine main() {
            mutable items: [Cell; 2] = [Cell { value: 1 }, Cell { value: 2 }];
            for_each::<Cell, clear>(@mutable items[..]);
        }",
    );
    let (files, root) = captured(package, source);
    let artifact = compile(product(files, root, package, &[]).unwrap(), None)
        .expect("the public core iterator checks its abstract callback and the selected body");
    let bytes = artifact.to_bytes();
    assert_eq!(
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
            .unwrap()
            .to_bytes(),
        bytes,
    );

    let broken = source.replace("item.value = 0;", "item.value = -1;");
    let (files, root) = captured(package, &broken);
    let diagnostics = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("cannot prove requires clause")),
        "an exclusive callback must reestablish its element default: {diagnostics:?}"
    );

    // Negative twin: a callback that may crash cannot satisfy ElementStep::apply (`crashes none`).
    let crashing = source.replace(
        "machine clear(item: @mutable Cell) satisfies ElementStep<Cell>::apply { item.value = 0; }",
        "machine clear(item: @mutable Cell) satisfies ElementStep<Cell>::apply crashes Trap if true { item.value = 0; }",
    );
    let (files, root) = captured(package, &crashing);
    let diagnostics = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        !diagnostics.is_empty(),
        "a crashing callback must be refused against ElementStep::apply's `crashes none`"
    );
}

#[test]
fn replacing_a_borrowed_field_retires_its_old_extent() {
    let package = PackageKeyIdentity::from_digest([0x7b; 32]).unwrap();
    let source = r#"
        data Buffer<'back> { bytes: @'back [u8]; }
        machine replace_bytes<'back>(item: @mutable Buffer<'back>, replacement: @'back [u8]) {
            item.bytes = replacement;
        }
        machine read<'back>(item: @mutable Buffer<'back>, replacement: @'back [u8])
        requires item.bytes.length > 0 {
            replace_bytes(item, replacement);
            let byte: u8 = item.bytes[0];
        }
        machine main() {}
    "#;
    let (files, root) = captured(package, source);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("does not follow from the premises in scope")),
        "{errors:?}",
    );
}

#[test]
fn an_ended_record_borrow_preserves_the_loan_stored_in_its_field() {
    let package = PackageKeyIdentity::from_digest([0x7c; 32]).unwrap();
    let source = r#"
        data Kept<'a> { bytes: @'a [u8]; }
        machine observe<'a>(item: @mutable Kept<'a>) { }
        machine first(bytes: @[u8]) -> u8 {
         transition bytes.length > 0 { true -> head(bytes), _ -> empty() }
         machine head(bytes: @[u8]) -> u8 requires bytes.length > 0 { bytes[0] }
         machine empty() -> u8 { 0 }
        }
        machine main() {
         mutable source: [u8; 2] = [1, 2];
         mutable kept: Kept = Kept { bytes: @source[..] };
         observe(@mutable kept);
         {actions}
        }
    "#;
    let compile_actions = |actions| {
        let (files, root) = captured(package, &source.replace("{actions}", actions));
        compile(product(files, root, package, &[]).unwrap(), None)
    };
    let errors = compile_actions("source[0] = 7; let seen: u8 = first(kept.bytes);").unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("conflicting reference remains live")),
        "{errors:?}",
    );
    compile_actions("let seen: u8 = first(kept.bytes); source[0] = 7;")
        .expect("the element may change after the field's final read");
}

#[test]
fn an_indexed_generic_borrow_can_end_before_the_next_suffix() {
    let package = PackageKeyIdentity::from_digest([0x78; 32]).unwrap();
    let (files, root) = captured(
        package,
        "machine observe<T>(item: @mutable T) {}
        machine walk<T>(items: @mutable [T]) terminates by items -> Slice::Length {
            transition items.length > 0 { true -> head(items), _ -> done() }
            machine head(items: @mutable [T]) requires items.length > 0 {
                observe::<T>(@mutable items[0]);
                walk::<T>(@mutable items[1..])
            }
            machine done() {}
        }
        machine main() {
            mutable items: [i32; 2] = [4, 7];
            walk::<i32>(@mutable items[..])
        }",
    );
    compile(product(files, root, package, &[]).unwrap(), None)
        .expect("the empty call finishes using the selected element before the next reborrow");
}

#[test]
fn projected_static_callback_keeps_only_the_selected_requirement() {
    let package = PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
    let source = r#"
        trait Ops { machine op(value: u64) -> u64; }
        trait Other { machine op(value: u64) -> u64; }
        machine compute(value: u64) -> u64 { value }
        FastOps satisfies Ops { Ops::op = compute; }
        OtherOps satisfies Other { Other::op = compute; }
        machine apply<const Action: Ops::op>(value: u64) -> u64 { Action(value) }
        machine main() { let result: u64 = apply::<FastOps::op>(42); }"#;
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None)
        .expect("the projected selection carries the Ops requirement");

    for (candidate, reason) in [
        ("compute", "must satisfy the exact requirement of `Action`"),
        ("OtherOps::op", "is bound to `Other::op`"),
    ] {
        let (files, root) = captured(package, &source.replace("FastOps::op", candidate));
        let errors = compile(product(files, root, package, &[]).unwrap(), None)
            .expect_err("sharing the realization does not grant a requirement binding");
        assert!(
            errors.iter().any(|error| error.message.contains(reason)),
            "{errors:?}"
        );
    }
}

#[test]
fn projected_static_callback_retains_the_trait_application() {
    let package = PackageKeyIdentity::from_digest([0x75; 32]).unwrap();
    let source = r#"
        trait Step<Element> { machine op(value: u64) -> u64; }
        machine compute(value: u64) -> u64 { value }
        First satisfies Step<u32> { Step::op = compute; }
        Second satisfies Step<u64> { Step::op = compute; }
        machine apply<const Action: Step<u32>::op>(value: u64) -> u64 { Action(value) }
        machine main() { let result: u64 = apply::<First::op>(42); }"#;
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None)
        .expect("the selected row carries Step<u32>");

    let (files, root) = captured(package, &source.replace("First::op", "Second::op"));
    let errors = compile(product(files, root, package, &[]).unwrap(), None)
        .expect_err("a different application of Step cannot supply the callback");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("is bound to")),
        "{errors:?}"
    );
}

#[test]
fn a_nested_machine_inherits_its_enclosing_nominal_callback_contract() {
    let package = PackageKeyIdentity::from_digest([0x79; 32]).unwrap();
    let client = r#"
        public trait Step<Element> {
            machine apply(item: @mutable Element);
        }
        public machine visit<Element, const Run: Step<Element>::apply>(items: @mutable [Element]) {
            transition items.length > 0 { true -> done(), _ -> done() }
            machine done() {}
        }
        machine reset(item: @mutable i32) satisfies Step<i32>::apply {}
        machine main() {
            mutable items: [i32; 1] = [1];
            visit::<i32, reset>(@mutable items[..])
        }"#;
    let (files, root) = captured(package, client);
    compile(product(files, root, package, &[]).unwrap(), None)
        .expect("the nested state captures the original Element and Run declarations");

    let mismatch = client.replace(
        "reset(item: @mutable i32) satisfies Step<i32>",
        "reset(item: @mutable u64) satisfies Step<u64>",
    );
    let (files, root) = captured(package, &mismatch);
    let errors = compile(product(files, root, package, &[]).unwrap(), None)
        .expect_err("a different Step application cannot supply the callback");
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("must satisfy the exact requirement of `Run`")),
        "{errors:?}"
    );
}

#[test]
fn lifetime_qualified_static_callbacks_check_and_reject_mismatches() {
    let package = PackageKeyIdentity::from_digest([0x7a; 32]).unwrap();
    let conformance_source = r#"
        data State<'ram> { ram: @'ram mutable u64; }
        trait Work<T> { machine run(state: @mutable T) -> u64; }
        Worker<'ram> satisfies Work<State<'ram>> {
            machine run(state: @mutable State<'ram>) -> u64 { $state.ram }
        }
        machine call<T, const Run: Work<T>::run>(state: @mutable T) -> u64 { Run(state) }
        machine enter<'ram>(ram: @'ram mutable u64) -> u64 {
            mutable state: State<'ram> = State { ram: ram };
            call::<State<'ram>, Worker::<'ram>::run>(@mutable state)
        }
        public machine entry() crashes? Trap {
            mutable ram: u64 = 42;
            transition enter(@mutable ram) == 42 { true -> {}, false -> { crash Trap; } }
        }"#;
    let (files, root) = captured(package, conformance_source);
    compile(product(files, root, package, &[]).unwrap(), None)
        .expect("lifetime-qualified conformance member callback must check");

    let standalone_source = r#"
        data State<'ram> { ram: @'ram mutable u64; }
        trait Work<T> { machine run(state: @mutable T) -> u64; }
        machine direct<'ram>(state: @mutable State<'ram>) -> u64 satisfies Work<State<'ram>>::run {
            $state.ram
        }
        machine call<T, const Run: Work<T>::run>(state: @mutable T) -> u64 { Run(state) }
        machine enter<'ram>(ram: @'ram mutable u64) -> u64 {
            mutable state: State<'ram> = State { ram: ram };
            call::<State<'ram>, direct::<'ram>>(@mutable state)
        }
        public machine entry() crashes? Trap {
            mutable ram: u64 = 42;
            transition enter(@mutable ram) == 42 { true -> {}, false -> { crash Trap; } }
        }"#;
    let (files, root) = captured(package, standalone_source);
    compile(product(files, root, package, &[]).unwrap(), None)
        .expect("lifetime-qualified standalone machine callback must check");

    // Negative twin 1: omitting required lifetime argument on `Worker<'ram>` is refused.
    let missing_lifetime = conformance_source.replace("Worker::<'ram>::run", "Worker::run");
    let (files, root) = captured(package, &missing_lifetime);
    assert!(
        compile(product(files, root, package, &[]).unwrap(), None).is_err(),
        "omitting a required conformance lifetime argument must be refused"
    );

    // Negative twin 2: passing a different lifetime `'other` than `State<'ram>` is refused.
    let mismatched_lifetime = r#"
        data State<'ram> { ram: @'ram mutable u64; }
        trait Work<T> { machine run(state: @mutable T) -> u64; }
        Worker<'ram> satisfies Work<State<'ram>> {
            machine run(state: @mutable State<'ram>) -> u64 { $state.ram }
        }
        machine call<T, const Run: Work<T>::run>(state: @mutable T) -> u64 { Run(state) }
        machine enter<'ram, 'other>(ram: @'ram mutable u64, _other: @'other u64) -> u64 {
            mutable state: State<'ram> = State { ram: ram };
            call::<State<'ram>, Worker::<'other>::run>(@mutable state)
        }
        public machine entry() {
            mutable ram: u64 = 42;
            let other: u64 = 7;
            _ = enter(@mutable ram, @other);
        }"#;
    let (files, root) = captured(package, mismatched_lifetime);
    let errors = compile(product(files, root, package, &[]).unwrap(), None)
        .expect_err("mismatched callback lifetime argument must be refused");
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("must satisfy the exact requirement of `Run`")),
        "{errors:?}"
    );

    // Negative twin 3: swapped pair lifetimes `'b, 'a` vs `Pair<'a, 'b>` is refused,
    // while matching `'a, 'b` succeeds.
    let pair_source = r#"
        data Pair<'a, 'b> { first: @'a mutable u64; second: @'b u64; }
        trait Work<T> { machine run(state: @mutable T) -> u64; }
        PairWorker<'x, 'y> satisfies Work<Pair<'x, 'y>> {
            machine run(state: @mutable Pair<'x, 'y>) -> u64 { $state.first +% $state.second }
        }
        machine call<T, const Run: Work<T>::run>(state: @mutable T) -> u64 { Run(state) }
        machine enter<'a, 'b>(first: @'a mutable u64, second: @'b u64) -> u64 {
            mutable pair: Pair<'a, 'b> = Pair { first: first, second: second };
            call::<Pair<'a, 'b>, PairWorker::<'a, 'b>::run>(@mutable pair)
        }
        public machine entry() {
            mutable first: u64 = 40;
            let second: u64 = 2;
            _ = enter(@mutable first, @second);
        }"#;
    let (files, root) = captured(package, pair_source);
    compile(product(files, root, package, &[]).unwrap(), None)
        .expect("matching two-lifetime conformance callback must check");

    let swapped_pair =
        pair_source.replace("PairWorker::<'a, 'b>::run", "PairWorker::<'b, 'a>::run");
    let (files, root) = captured(package, &swapped_pair);
    let errors = compile(product(files, root, package, &[]).unwrap(), None)
        .expect_err("swapped lifetime arguments must be refused");
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("must satisfy the exact requirement of `Run`")),
        "{errors:?}"
    );

    // Negative twin 4: wrong lifetime arity is refused.
    let wrong_arity = pair_source.replace("PairWorker::<'a, 'b>::run", "PairWorker::<'a>::run");
    let (files, root) = captured(package, &wrong_arity);
    assert!(
        compile(product(files, root, package, &[]).unwrap(), None).is_err(),
        "wrong lifetime argument arity must be refused"
    );

    // Negative twin 5: out-of-scope lifetime argument is refused.
    let unknown_lifetime =
        conformance_source.replace("Worker::<'ram>::run", "Worker::<'missing>::run");
    let (files, root) = captured(package, &unknown_lifetime);
    assert!(
        compile(product(files, root, package, &[]).unwrap(), None).is_err(),
        "out-of-scope lifetime argument must be refused"
    );

    // Negative twin 6: mismatched lifetime on standalone machine callback is refused.
    let standalone_mismatch = r#"
        data State<'ram> { ram: @'ram mutable u64; }
        trait Work<T> { machine run(state: @mutable T) -> u64; }
        machine direct<'ram>(state: @mutable State<'ram>) -> u64 satisfies Work<State<'ram>>::run {
            $state.ram
        }
        machine call<T, const Run: Work<T>::run>(state: @mutable T) -> u64 { Run(state) }
        machine enter<'ram, 'other>(ram: @'ram mutable u64, _other: @'other u64) -> u64 {
            mutable state: State<'ram> = State { ram: ram };
            call::<State<'ram>, direct::<'other>>(@mutable state)
        }
        public machine entry() {
            mutable ram: u64 = 42;
            let other: u64 = 7;
            _ = enter(@mutable ram, @other);
        }"#;
    let (files, root) = captured(package, standalone_mismatch);
    let errors = compile(product(files, root, package, &[]).unwrap(), None)
        .expect_err("mismatched lifetime on standalone machine callback must be refused");
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("must satisfy the exact requirement of `Run`")),
        "{errors:?}"
    );

    // Positive: forwarding a lifetime-qualified callback through an outer generic machine.
    let forwarded_source = r#"
        data State<'ram> { ram: @'ram mutable u64; }
        trait Work<T> { machine run(state: @mutable T) -> u64; }
        Worker<'ram> satisfies Work<State<'ram>> {
            machine run(state: @mutable State<'ram>) -> u64 { $state.ram }
        }
        machine call<T, const Run: Work<T>::run>(state: @mutable T) -> u64 { Run(state) }
        machine forward<U, const Cb: Work<U>::run>(state: @mutable U) -> u64 {
            call::<U, Cb>(state)
        }
        machine enter<'ram>(ram: @'ram mutable u64) -> u64 {
            mutable state: State<'ram> = State { ram: ram };
            forward::<State<'ram>, Worker::<'ram>::run>(@mutable state)
        }
        public machine entry() crashes? Trap {
            mutable ram: u64 = 42;
            transition enter(@mutable ram) == 42 { true -> {}, false -> { crash Trap; } }
        }"#;
    let (files, root) = captured(package, forwarded_source);
    compile(product(files, root, package, &[]).unwrap(), None).expect(
        "forwarding a lifetime-qualified static callback through a generic machine must check",
    );
}

#[test]
fn a_nominal_callback_uses_the_values_of_its_closed_trait_indices() {
    let package = PackageKeyIdentity::from_digest([0x50; 32]).unwrap();
    let check = |parameter: &str, supplied: &str, required: &str, size_body: &str| {
        let source = format!(
            "data Key<const Index: u64> {{ field: u8; }}
             trait Tagged<{parameter}> {{ machine enter(value: u64) -> u64; }}
             machine size() -> u64 {size_body}
             machine step(value: u64) -> u64 satisfies Tagged<{supplied}>::enter {{ value }}
             machine apply<const Step: Tagged<{required}>::enter>(value: u64) -> u64 {{
                 Step(value)
             }}
             machine main() {{ _ = apply::<step>(9u64); }}"
        );
        let (files, root) = captured(package, &source);
        compile(product(files, root, package, &[]).unwrap(), None)
    };
    let seven = "reaches none { 7u64 }";
    for (supplied, required) in [("size()", "7u64"), ("7u64", "size()"), ("size()", "size()")] {
        check("const N: u64", supplied, required, seven)
            .expect("equal closed arguments select the same requirement");
    }
    for (supplied, required) in [("size()", "8u64"), ("8u64", "size()")] {
        let errors = check("const N: u64", supplied, required, seven)
            .expect_err("unequal values cannot match");
        assert!(
            errors.iter().any(|e| e
                .message
                .contains("must satisfy the exact requirement of `Step`")),
            "{errors:?}"
        );
    }
    check("T", "Key<size()>", "Key<7u64>", seven)
        .expect("a nested type application keeps its computed argument");
    let errors = check("T", "Key<8u64>", "Key<size()>", seven)
        .expect_err("a nested argument must match its value");
    assert!(
        errors.iter().any(|e| e
            .message
            .contains("must satisfy the exact requirement of `Step`")),
        "{errors:?}"
    );
    let errors = check(
        "const N: u64",
        "size()",
        "size()",
        "crashes Trap { crash Trap; }",
    )
    .expect_err("matching spellings must still evaluate both arguments");
    assert!(
        errors.iter().any(|e| e.message.contains("Trap")),
        "{errors:?}"
    );
}

#[test]
fn the_callback_contract_owns_its_dependency_on_an_unsubstituted_type() {
    let client = PackageKeyIdentity::from_digest([0x7b; 32]).unwrap();
    let library = PackageKeyIdentity::from_digest([0x7c; 32]).unwrap();
    let types = PackageKeyIdentity::from_digest([0x7d; 32]).unwrap();
    let (mut files, root) = captured(
        client,
        "public machine visit<T, const Run: |api|::Step<T>::apply>(items: @mutable [T]) {
            transition items.length > 0 { true -> done(), _ -> done() }
            machine done() {}
        }
        public machine main() {
            mutable items: [i32; 1] = [1];
            visit::<i32, |api|::reset>(@mutable items[..])
        }",
    );
    let api = capture_file(
        &mut files,
        "library",
        library,
        "callback.omg",
        "public trait Step<T> {
            machine apply(item: @mutable T, stamp: |types|::Token);
        }
        public machine reset(item: @mutable i32, stamp: |types|::Token)
            satisfies Step<i32>::apply {}",
    );
    let token = capture_file(
        &mut files,
        "types",
        types,
        "types.omg",
        "public data Token { value: i32; }",
    );
    let mut stage = product(files, root, client, &[]).unwrap();
    stage.parsed.roots.extend([api, token]);
    stage.parsed.imports.extend([
        SourceScopedTopLevelBinding::file_import(root, api, "api"),
        SourceScopedTopLevelBinding::file_import(api, token, "types"),
    ]);
    stage.product.declaration_scope =
        Some(Arc::new(ProductDeclarationScope::from_direct_dependencies(
            &[client, library, types],
            [(client, library), (library, types)],
        )));
    compile(stage, None).expect("only the callback library names Token");
}

#[test]
fn a_nested_generic_callback_can_update_a_plain_record() {
    let package = PackageKeyIdentity::from_digest([0x76; 32]).unwrap();
    let source = r#"
        data Item { value: i32; }
        trait Modify<T> { machine apply(value: @mutable T); }
        machine mark(item: @mutable Item) satisfies Modify<Item>::apply { item.value = 42; }
        machine invoke<T, const F: Modify<T>::apply>(item: @mutable T) {
            child(item)
            machine child(item: @mutable T) { F(item); }
        }
        public machine run() -> i32 {
            mutable item: Item = Item { value: 1 };
            invoke::<Item, mark>(@mutable item);
            item.value
        }"#;
    let (files, root) = captured(package, source);
    let program = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    let bytes = program.to_bytes();
    let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(reopened.to_bytes(), bytes);
}

#[test]
fn a_static_callback_requirement_reads_the_type_supplied_by_its_generic_machine() {
    let package = PackageKeyIdentity::from_digest([0x75; 32]).unwrap();
    let source = "data Item { value: i32; }
        trait Modify<T> { machine apply(value: @mutable T); }
        machine mark(value: @mutable Item) satisfies Modify<Item>::apply { value.value = 42; }
        machine modify<T, const F: Modify<T>::apply>(value: @mutable T) { F(value); }
        public machine run() -> i32 {
            mutable item: Item = Item { value: 1 };
            modify::<Item, mark>(@mutable item);
            item.value
        }";
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();
}

#[test]
fn a_nested_machine_uses_the_applied_callback_from_its_lexical_scope() {
    let package = PackageKeyIdentity::from_digest([0x73; 32]).unwrap();
    let source = r#"
        data Item { value: i32; }
        data OtherItem { value: i32; }
        trait Get<T> { machine receive(value: i32) -> i32; }
        machine get(value: i32) -> i32 satisfies Get<Item>::receive { value }
        machine read<T, const F: Get<T>::receive>(value: i32) -> i32 {
            child(value)
            machine child(value: i32) -> i32 { F(value) }
        }
        public machine run() -> i32 {
            let item: Item = Item { value: 42 };
            read::<Item, get>(item.value)
        }"#;
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    let different_application = source.replace("satisfies Get<Item>", "satisfies Get<OtherItem>");
    let (files, root) = captured(package, &different_application);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("must satisfy the exact requirement")),
        "{errors:?}"
    );
}

#[test]
fn a_nested_callback_reads_its_argument_type_in_the_supplying_machine() {
    let package = PackageKeyIdentity::from_digest([0x59; 32]).unwrap();
    let source = "data Item { value: i32; }
        trait Get<T> { machine receive(value: @T) -> i32; }
        machine get(value: @Item) -> i32 satisfies Get<Item>::receive { value.value }
        machine read<T, const F: Get<T>::receive>(value: @T) -> i32 {
            child(value)
            machine child(value: @T) -> i32 { F(value) }
        }
        public machine run() -> i32 {
            let item: Item = Item { value: 42 };
            read::<Item, get>(@item)
        }";
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();
}

#[test]
fn a_requirement_reads_nested_nominal_arguments_in_its_own_type_scope() {
    let package = PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
    let source = r#"
        data Reading {}
        data Writing {}
        data Stamp<T> { value: u32; }
        boundary trait Echo<T> {
            machine carry(input: Stamp<Stamp<T>>) -> Stamp<Stamp<T>> reaches none;
        }
        First satisfies Echo<Reading> {
            machine carry(input: Stamp<Stamp<Reading>>) -> Stamp<Stamp<Reading>> { input }
        }
        Second satisfies Echo<Writing> {
            machine carry(input: Stamp<Stamp<Writing>>) -> Stamp<Stamp<Writing>> { input }
        }
        machine main() {}
    "#;
    let check = |source: &str| {
        let (files, root) = captured(package, source);
        source_compiler::check(
            product(files, root, package, &[]).unwrap(),
            &mut Default::default(),
        )
    };
    check(source).unwrap();
    let wrong = source.replace(
        "-> Stamp<Stamp<Writing>> { input }",
        "-> Stamp<Stamp<Reading>> { input }",
    );
    let errors = check(&wrong).expect_err("the second provider promises a different record");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("differs from its requirement")),
        "{errors:?}"
    );
}

#[test]
fn a_requirement_keeps_its_domain_index_inside_a_record_result() {
    let package = PackageKeyIdentity::from_digest([0x73; 32]).unwrap();
    let source = r#"
        data Read {}
        data Write {}
        data Token { value: u32; }
        domain<P> Token::Issued<P>;
        data Receipt<T> { value: T; }
        boundary trait Forward<P> {
            machine pass(input: Receipt<Token in Issued<P>>) -> Receipt<Token in Issued<P>>
                reaches none;
        }
        Reader satisfies Forward<Read> {
            machine pass(input: Receipt<Token in Issued<Read>>) -> Receipt<Token in Issued<Read>> { input }
        }
        Writer satisfies Forward<Write> {
            machine pass(input: Receipt<Token in Issued<Write>>) -> Receipt<Token in Issued<Write>> { input }
        }
        machine main() {}
    "#;
    let check = |source: &str| {
        let (files, root) = captured(package, source);
        source_compiler::check(
            product(files, root, package, &[]).unwrap(),
            &mut Default::default(),
        )
    };
    check(source).unwrap();
    let wrong = source.replace(
        "-> Receipt<Token in Issued<Write>> {",
        "-> Receipt<Token in Issued<Read>> {",
    );
    let errors = check(&wrong).expect_err("the writer returns a receipt issued to another policy");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("differs from its requirement")),
        "{errors:?}"
    );
}

#[test]
fn inherited_provider_methods_keep_the_declaring_application_and_result() {
    let package = PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
    let source = "public boundary trait Reading<T> {
            machine read() -> T reaches none;
        }
        public boundary trait OpenChild<T>: Reading<T> {}
        public boundary trait Narrow: Reading<u32> {}
        public NarrowSupply satisfies Narrow {
            machine read() -> u32 reaches none { 17u32 }
        }
        public WideSupply satisfies Reading<u64> {
            machine read() -> u64 reaches none { 29u64 }
        }";
    let (files, root) = captured(package, source);
    let artifact = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    let module = artifact.semantic_module();
    let candidates = &module.interfaces.provider_candidates;
    assert_eq!(candidates.len(), 2);
    assert_eq!(
        candidates[0].source_requirement_identity,
        candidates[1].source_requirement_identity
    );
    assert_ne!(
        candidates[0].receiving_application,
        candidates[1].receiving_application
    );
    for candidate in candidates {
        assert_eq!(
            candidate.declaration_application,
            candidate.receiving_application
        );
        let boundary = module.boundary_machine(candidate.boundary).unwrap();
        let service = boundary.owning_service.unwrap();
        let receiver = module
            .interfaces
            .services
            .iter()
            .find(|row| row.id == service)
            .unwrap();
        assert_eq!(receiver.identity, candidate.receiving_application);
    }

    let wrong = source.replace(
        "-> u32 reaches none { 17u32 }",
        "-> u64 reaches none { 17u64 }",
    );
    let (files, root) = captured(package, &wrong);
    assert!(compile(product(files, root, package, &[]).unwrap(), None).is_err());
}

#[test]
fn selected_requirement_reach_keeps_its_receiver_arguments() {
    let package = PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
    let source = "public boundary trait Reading<T> {
            machine read() -> u64 reaches Reading<T>;
        }
        public Narrow satisfies Reading<u32> {
            machine read() -> u64 reaches Reading<u32> { 17u64 }
        }
        public Wide satisfies Reading<u64> {
            machine read() -> u64 reaches Reading<u64> { 29u64 }
        }
        public Quiet satisfies Reading<u16> {
            machine read() -> u64 reaches none { 41u64 }
        }";
    let (files, root) = captured(package, source);
    let artifact = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    let module = artifact.semantic_module();
    let candidates = &module.interfaces.provider_candidates;
    assert_eq!(candidates.len(), 3);
    let mut applications = Vec::new();
    let mut pure_count = 0usize;
    for candidate in candidates {
        let boundary = module.boundary_machine(candidate.boundary).unwrap();
        let receiver = boundary.owning_service.unwrap();
        assert_eq!(boundary.published_service_ceiling, [receiver]);
        assert!(boundary.published_synchronous_entries.is_empty());
        let selected = module.machine(candidate.candidate).unwrap();
        let provider_name = module
            .identities
            .text(candidate.provider_identity)
            .unwrap_or_default();
        if provider_name.contains("Quiet") {
            assert!(selected.contract.published_service_ceiling.is_empty());
            pure_count += 1;
        } else {
            assert!(
                provider_name.contains("Narrow") || provider_name.contains("Wide"),
                "unexpected provider identity: {provider_name}"
            );
            assert_eq!(selected.contract.published_service_ceiling, [receiver]);
        }
        applications.push(receiver);
    }
    assert_eq!(pure_count, 1);
    assert_ne!(applications[0], applications[1]);
    assert_ne!(applications[0], applications[2]);
    assert_ne!(applications[1], applications[2]);
}

#[test]
fn requirement_lengths_can_compute_with_trait_and_method_inputs() {
    let package = PackageKeyIdentity::from_digest([0x74; 32]).unwrap();
    let source = "public boundary trait T {
        machine f<const N: u64, const A: [u8; N + 1]>() reaches none;
    }
    public trait Grid<const Width: u64> {
        machine set<const Height: u64, const Rows: [[u8; Width + 1]; Height + 2]>(
            row: @[u8; Width + 1]
        );
        machine get(row: @[u8; Width + 1]);
    }
    public machine published() {}";
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    for parameter in ["N", "Width", "Height"] {
        let signed = source.replace(&format!("{parameter}: u64"), &format!("{parameter}: i32"));
        let (files, root) = captured(package, &signed);
        let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
        assert!(
            errors.iter().any(|error| error
                .message
                .contains("array length needs an unsigned integer")),
            "{parameter}: {errors:?}"
        );
    }
}

#[test]
fn a_const_array_argument_uses_a_machine_length() {
    let package = PackageKeyIdentity::from_digest([0x7a; 32]).unwrap();
    let direct = "machine width() -> u64 { 2u64 }
    machine take<const A: [u64; width()]>() -> u64 { A[0] }
    machine probe() -> u64 { take::<([4, 5])>() }
    public machine published() -> u64 { probe() }";
    let nested = "machine width() -> u64 { 2u64 }
    machine take<const A: [[u64; width()]; width()]>() {}
    machine probe() { take::<([[4, 5], [3, 9]])>(); }
    public machine published() { probe(); }";
    let bound = "machine width() -> u64 { 2u64 }
    machine take<const N: u64, const A: [u64; N + 1]>() {}
    machine probe() { take::<width(), ([4, 5, 6])>(); }
    public machine published() { probe(); }";
    let named = "machine width() -> u64 { 2u64 }
    const WIDTH: u64 = width();
    machine take<const A: [u64; WIDTH]>() {}
    machine probe() { take::<([4, 5])>(); }
    public machine published() { probe(); }";
    let supplied = "machine width() -> u64 { 2u64 }
    machine take<T, const A: T>() {}
    machine probe() { take::<[u64; width()], ([4, 5])>(); }
    public machine published() { probe(); }";
    for source in [direct, nested, bound, named, supplied] {
        let (files, root) = captured(package, source);
        compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    }

    let oversized = direct.replace("([4, 5])", "([4, 5, 6])");
    let (files, root) = captured(package, &oversized);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("expects an array with 2 elements")),
        "{errors:?}"
    );
}

#[test]
fn constant_arguments_acknowledge_only_the_cast_operand() {
    let package = PackageKeyIdentity::from_digest([0x7d; 32]).unwrap();
    let valid = "machine take<const A: [u64; 9]>() {}
    public machine published() {
        take::<([((5 / 2) * 2) as u64, (5u64 / 2) * 2, (3 / 2 + 1 / 2) as u64, (3 / 2 / (1 / 2)) as u64, (255u8 as u64) + 1, (5 as u64) / 2, (18446744073709551615 / 2 * 2) as u64, ((1 / 2 - 1) * 2 + 3) as u64, (5 / 2 * 2) as u64 % 2])>();
    }";
    let (files, root) = captured(package, valid);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    for (expression, reason) in [
        ("1u8 as bool as u64", "no exact conversion"),
        ("(5 / 2) * 2 as u64", "exact value 5/2"),
        ("(5 / 2) as u64", "exact value 5/2"),
        ("((5 / 2) as u64) * 2", "exact value 5/2"),
        ("(5 / 0 * 0) as u64", "no exact rational meaning"),
        ("(256 / 2 * 2) as u8", "does not fit in `u8`"),
        ("(5 / 2 * 2u64) as u64", "exact value 5/2"),
        ("(5 / 2 * 2) as u8", "no implicit scalar conversion"),
        ("(255u8 + 1) as u64", "may overflow `u8`"),
        ("((5 / 2) * 2 + 0u64) as u64", "calculation is fractional"),
    ] {
        let invalid = format!(
            "machine take<const A: [u64; 1]>() {{}}
            public machine published() {{ take::<([{expression}])>(); }}"
        );
        let (files, root) = captured(package, &invalid);
        let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
        assert!(
            errors.iter().any(|error| error.message.contains(reason)),
            "{expression}: {errors:?}"
        );
    }
}

#[test]
fn constant_arguments_distinguish_exact_and_typed_division() {
    let package = PackageKeyIdentity::from_digest([0x7c; 32]).unwrap();
    let valid = "machine take<const A: [u64; 6]>() {}
    public machine published() {
        take::<([6 / 2, 7u64 / 2, 7 / 2u64, 7u64 % 2, (7u64 / 2) * 2, 18446744073709551615 / 3])>();
    }";
    let (files, root) = captured(package, valid);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    for (expression, reason) in [
        ("7 / 2", "exact value 7/2"),
        ("(7 / 2) * 2", "calculation is fractional"),
        ("6 % 2", "type at least one operand"),
        ("(6 / 2) % 2", "type at least one operand"),
        ("1u64 / 0", "divisor must be proven nonzero"),
        ("1u64 % 0", "divisor must be proven nonzero"),
    ] {
        let invalid = format!(
            "machine take<const A: [u64; 1]>() {{}}
            public machine published() {{ take::<([{expression}])>(); }}"
        );
        let (files, root) = captured(package, &invalid);
        let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
        assert!(
            errors.iter().any(|error| error.message.contains(reason)),
            "{expression}: {errors:?}"
        );
    }
}

#[test]
fn a_const_array_argument_preserves_narrow_integer_widths() {
    let package = PackageKeyIdentity::from_digest([0x7e; 32]).unwrap();
    let valid = "machine take<const A: [u7; 2]>() {}
    public machine probe() { take::<([5u7, 126u7 + 1])>(); }";
    let (files, root) = captured(package, valid);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    for (element, reason) in [
        ("128u7", "outside `u7`"),
        ("127u7 + 1", "overflow `u7`"),
        ("5u8", "no implicit scalar conversion"),
    ] {
        let invalid = valid.replace("126u7 + 1", element);
        let (files, root) = captured(package, &invalid);
        let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
        assert!(
            errors.iter().any(|error| error.message.contains(reason)),
            "{element}: {errors:?}"
        );
    }
}

#[test]
fn a_const_array_argument_uses_the_full_unsigned_range() {
    let package = PackageKeyIdentity::from_digest([0x7b; 32]).unwrap();
    let source = "machine take<const N: u64, const A: [u64; N * 2 - 8589934590]>() {}
    public machine published() {
        take::<4294967296, ([9223372036854775808 + 9223372036854775807, 4294967296 * 2])>();
    }";
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    for invalid in [
        source.replace("9223372036854775807", "9223372036854775808"),
        source.replace("4294967296 * 2", "9223372036854775808 * 2"),
    ] {
        let (files, root) = captured(package, &invalid);
        let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
        assert!(
            errors.iter().any(|error| error
                .message
                .contains("18446744073709551616, which does not fit in `u64`")),
            "{errors:?}"
        );
    }

    let anonymous = "machine take<const A: [u8; 2]>() {}
    public machine published() { take::<([255 + 1 - 1, 0 * 256])>(); }";
    let (files, root) = captured(package, anonymous);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    for (invalid, reason) in [
        (
            anonymous.replace("255 + 1 - 1", "255u8 + 1u8 - 1u8"),
            "overflow `u8`",
        ),
        (anonymous.replace("0 * 256", "0u8 * 256"), "256"),
        (
            anonymous.replace("255 + 1 - 1", "255 + 1"),
            "does not fit in `u8`",
        ),
    ] {
        let (files, root) = captured(package, &invalid);
        let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
        assert!(
            errors.iter().any(|error| error.message.contains(reason)),
            "{errors:?}"
        );
    }
}

#[test]
fn a_const_array_argument_waits_for_its_declared_length() {
    let package = PackageKeyIdentity::from_digest([0x79; 32]).unwrap();
    let repeated = "machine take<const A: [u64; 1 + 1]>() {}
    machine probe() { take::<([6, 7])>(); take::<([4, 5])>(); }
    public machine published() { probe(); }";
    let nested = "machine take<const A: [[u64; 1 + 1]; 6 / 2]>() {}
    machine probe() { take::<([[4, 5], [6, 7], [1, 2]])>(); }
    public machine published() { probe(); }";
    let read = "machine take<const A: [u64; 1 + 1]>() -> u64 { A[0] }
    machine probe() -> u64 { take::<([4, 5])>() }
    public machine published() -> u64 { probe() }";
    for source in [repeated, nested, read] {
        let (files, root) = captured(package, source);
        compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    }

    let oversized = repeated.replace("([4, 5])", "([4, 5, 6])");
    let (files, root) = captured(package, &oversized);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("expects an array with 2 elements")),
        "{errors:?}"
    );
}

#[test]
fn a_direct_call_checks_computed_array_lengths() {
    let package = PackageKeyIdentity::from_digest([0x78; 32]).unwrap();
    let repeated = "machine take<const N: u64, const A: [u64; N + 1]>() {}
    public machine published() {
        take::<1, ([4, 5])>();
        take::<2, ([3, 4, 5])>();
    }";
    let nested = "machine take<const N: u64, const A: [[u64; N + 1]; N + 2]>() {}
    public machine published() { take::<1, ([[4, 5], [7, 9], [1, 0]])>(); }";
    let sum = "machine take<const N: u64, const M: u64, const A: [u64; N + M]>() -> u64 { N }
    public machine published() -> u64 { take::<1, 1, ([4, 5])>() }";
    for source in [repeated, nested, sum] {
        let (files, root) = captured(package, source);
        compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    }
    let oversized = repeated.replace("([4, 5])", "([4, 5, 6])");
    let (files, root) = captured(package, &oversized);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("expects an array with 2 elements")),
        "{errors:?}"
    );
}

#[test]
fn a_direct_call_evaluates_closed_array_arguments() {
    let package = PackageKeyIdentity::from_digest([0x77; 32]).unwrap();
    let statement = "machine take<const N: u64, const A: [u64; N]>() {}
    machine probe() { take::<2, ([4, 5])>(); }
    public machine published() { probe(); }";
    let expression = "machine first<const A: [u64; 2]>() -> u64 { A[0] }
    public machine published() -> u64 { first::<([4, 5])>() }";
    for valid in [
        statement.to_owned(),
        statement.replace("; N]", "; 2]"),
        statement
            .replace("N: u64", "N: u32")
            .replace("4, 5", "3 + 1, 5"),
        expression.to_owned(),
    ] {
        let (files, root) = captured(package, &valid);
        compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    }
    for (elements, reason) in [
        ("4, 5, 6", "expects an array with 2 elements"),
        ("4, true", "array element it initializes requires `u64`"),
    ] {
        let (files, root) = captured(package, &statement.replace("4, 5", elements));
        let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
        assert!(
            errors.iter().any(|error| error.message.contains(reason)),
            "{errors:?}"
        );
    }
}

#[test]
fn a_specialization_publishes_the_bound_array_carrier() {
    let package = PackageKeyIdentity::from_digest([0x75; 32]).unwrap();
    let source = "machine take<const N: u64, const A: [u64; N]>() {}
    machine probe<const N: u64>() { take::<2, ([N, 5])>(); }
    public machine published() { probe::<4>(); }";
    let named = source.replace("([N, 5])", "ITEMS");
    for valid in [
        source.to_owned(),
        source.replace("; N]", "; 2]"),
        format!("const ITEMS: [u64; 2] = [4, 5]; {named}"),
    ] {
        let (files, root) = captured(package, &valid);
        compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    }

    let short = source.replace("take::<2,", "take::<3,");
    let (files, root) = captured(package, &short);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("supplies 2 elements, but the declared length is 3")),
        "{errors:?}"
    );
}

#[test]
fn a_generic_call_supplies_its_computed_static_array_lengths() {
    let package = PackageKeyIdentity::from_digest([0x76; 32]).unwrap();
    // An ordinary parameter and two static arrays share one computed input.
    // The caller's N supplies an element, not the callee's length.
    let shared = "machine take<const N: u64, const A: [u64; N + 1], const B: [u64; N + 1]>(
        bytes: @[u64; N + 1]) {}
    machine probe<const N: u64>() {
        let bytes: [u64; 2] = [1, 2];
        take::<1, ([N, 5]), ([6, N])>(@bytes);
    }
    public machine published() { probe::<4>(); }";
    // The outer dimension is discovered before the inner dimension.
    let nested = "machine take<const N: u64, const A: [[u64; N + 1]; N + 2]>() {}
    machine probe<const N: u64>() { take::<1, ([[N, 5], [4, N], [N, 2]])>(); }
    public machine published() { probe::<4>(); }";
    for source in [shared, nested] {
        let (files, root) = captured(package, source);
        compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    }

    let oversized = shared.replace("([6, N])", "([6, N, 7])");
    let (files, root) = captured(package, &oversized);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("supplies 3 elements, but the declared length is 2")),
        "{errors:?}"
    );
}

#[test]
fn computed_array_lengths_are_available_to_const_binders() {
    let package = PackageKeyIdentity::from_digest([0x73; 32]).unwrap();
    let source = "machine f<const N: u64, const A: [u8; N + 1]>() {}
    machine nested<const N: u64, const M: u64, const Rows: [[u8; N + 1]; M + 2],
        const Row: [u8; N + 1]>(bytes: @[u8; N + 1]) {}
    public machine published() {}";
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    let signed = "machine f<const N: i32, const A: [u8; N + 1]>() {}";
    let (files, root) = captured(package, signed);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("array length needs an unsigned integer")),
        "{errors:?}"
    );
}

#[test]
fn requirement_arrays_can_use_enclosing_trait_lengths() {
    let package = PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
    let source = "public trait Table<const Width: u64> {
        machine install<const Row: [u8; Width]>();
    }
    public boundary trait Matrix<const Width: u64> {
        machine update<const Height: u32, const Rows: [[u8; Width]; Height]>() reaches none;
        machine read(row: @[u8; Width]) reaches none;
    }
    public machine published() {}";
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    let signed = source.replacen("const Width: u64", "const Width: i32", 1);
    let (files, root) = captured(package, &signed);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("unsigned carrier")),
        "{errors:?}"
    );
}

#[test]
fn requirement_array_binders_use_their_own_const_inputs() {
    let package = PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
    let source = "public boundary trait Registry {
        machine install<const N: u64, const M: u32, const Left: [u8; N], const Right: [u8; M]>(
            tag: u64, bytes: @[u8; N]
        ) reaches none;
        machine reset<const Count: u64, const Rows: [[u8; Count]; 2]>() reaches none;
    }
    public machine published() {}";
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    let signed = source.replace("const M: u32", "const M: i32");
    let (files, root) = captured(package, &signed);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("unsigned carrier")),
        "{errors:?}"
    );
}

#[test]
fn const_service_terms_are_values_in_the_callers_scope() {
    let package = PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
    let source = "public boundary trait Sensor<const Id: u64> {
            machine read() -> u64 reaches none;
        }
        public boundary trait Reader {
            machine poll() reaches Sensor<17u64> + Sensor<29u64> invokes Sensor<17u64>;
        }
        public machine published() reaches Sensor<17u64> + Sensor<29u64> invokes Sensor<17u64> {}";
    let (files, root) = captured(package, source);
    let artifact = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    let module = artifact.semantic_module();
    let published = module
        .machines
        .iter()
        .find(|machine| machine.contract.published_service_ceiling.len() == 2)
        .unwrap();
    let reachable = &published.contract.published_service_ceiling;
    let entries = &published.contract.published_synchronous_entries;
    assert_eq!(entries.len(), 1);
    assert!(reachable.contains(&entries[0]));
    let receiving = module
        .interfaces
        .services
        .iter()
        .find(|service| service.id == entries[0])
        .unwrap();
    let identity = module.identities.text(receiving.identity).unwrap();
    assert!(identity.contains("arguments(integer(17))"), "{identity}");
}

#[test]
fn a_generic_call_forwards_the_callers_const_service_argument() {
    let package = PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
    let source = "public boundary trait Sensor<const Id: u64> {
            machine read() -> u64 reaches Sensor<Id>;
        }
        public machine poll<const K: u64>() -> u64 reaches Sensor<K> { Sensor::<K>::read() }
        public machine first() -> u64 reaches Sensor<17u64> { poll::<17u64>() }
        public machine second() -> u64 reaches Sensor<29u64> { poll::<29u64>() }";
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    let wrong = source.replace(
        "second() -> u64 reaches Sensor<29u64>",
        "second() -> u64 reaches Sensor<17u64>",
    );
    let (files, root) = captured(package, &wrong);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors.iter().any(|error| error.message.contains("Sensor")
            && error.message.contains("second")
            && error.message.contains("service reach")),
        "{errors:?}"
    );
}

#[test]
fn applied_service_reaches_none_and_transitive_parent_closure() {
    let package = PackageKeyIdentity::from_digest([0x73; 32]).unwrap();
    let source = r#"
        public trait Ordinary<const Id: u64> {}
        public boundary trait Parent<const Id: u64> {
            machine ping() reaches Parent<Id>;
        }
        public boundary trait Child<const Id: u64>: Parent<0u64> + Ordinary<Id> {}
        public boundary trait GrandChild<const Id: u64>: Child<Id> + Ordinary<Id> {}
        public boundary trait Silent<const Id: u64> {
            machine total() -> u64 reaches none;
        }
        public machine quiet_caller() -> u64 reaches none {
            Silent::<17u64>::total()
        }
        public machine closed_parent_caller() reaches GrandChild<17u64> {
            Parent::<0u64>::ping();
        }
    "#;
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).expect(
        "reaches none requirement adds no reach and transitive parent closure substitutes 0u64",
    );

    let wrong_parent = source.replace("Parent::<0u64>::ping();", "Parent::<17u64>::ping();");
    let (files, root) = captured(package, &wrong_parent);
    assert!(
        compile(product(files, root, package, &[]).unwrap(), None).is_err(),
        "GrandChild<17u64> closes to Parent<0u64>, not Parent<17u64>"
    );

    let bare_service = source.replace("reaches GrandChild<17u64>", "reaches GrandChild");
    let (files, root) = captured(package, &bare_service);
    let errors = compile(product(files, root, package, &[]).unwrap(), None)
        .expect_err("bare parameterized boundary trait must reject");
    assert!(
        errors.iter().any(|error| {
            error.message.contains("requires an explicit application")
                && error.message.contains("GrandChild<Id>")
        }),
        "{errors:?}"
    );
}

#[test]
fn recursion_substitutes_a_forwarded_callbacks_published_reach() {
    let package = PackageKeyIdentity::from_digest([0x7a; 32]).unwrap();
    let source = "boundary trait Feed { machine load() -> u32 reaches Feed; }
        trait Number { machine answer() -> u32; }
        machine seven() -> u32 satisfies Number::answer reaches none { 7u32 }
        machine repeat<const F: Number::answer>(count: u32) -> u32 terminates by count {
            transition count > 0u32 {
                true -> repeat::<F>(count - 1u32),
                false -> F()
            }
        }
        public machine main() -> u32 reaches none { repeat::<seven>(3u32) }";
    let (files, root) = captured(package, source);
    let pure = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    let bytes = pure.to_bytes();
    let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(reopened.to_bytes(), bytes);

    let effectful = source.replace("reaches none { 7u32 }", "reaches Feed { Feed::load() }");
    let (files, root) = captured(package, &effectful);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.message.contains("machine `main` reaches `none`")
                && error.message.contains("call of `repeat`")
                && error.message.contains("Feed")
        }),
        "{errors:?}"
    );
}

#[test]
fn a_forwarded_static_callback_keeps_its_declared_requirement() {
    let package = PackageKeyIdentity::from_digest([0x73; 32]).unwrap();
    let source = "trait Number { machine number() -> i32; }
        trait Other { machine number() -> i32; }
        machine answer() -> i32 satisfies Number::number { 42 }
        machine inner<const G: Number::number>() -> i32 { G() }
        machine outer<const F: Number::number>() -> i32 { inner::<F>() }
        public machine run() -> i32 { outer::<answer>() }";
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    let wrong = source.replace("G: Number::number", "G: Other::number");
    let (files, root) = captured(package, &wrong);
    let diagnostics = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        diagnostics
            .iter()
            .any(|error| error.message.contains("another requirement binding")),
        "{diagnostics:?}"
    );
}

#[test]
fn invocation_ceiling_follows_callable_parameter_aliases() {
    let package = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
    let check = |ceiling: &str, body: &str| {
        let source = format!(
            "data Callback = machine() -> u64 reaches none;
             machine zero() -> u64 reaches none {{ 0u64 }}
             machine forward(selected: Callback) -> u64 invokes selected {{ selected() }}
             machine probe(other: Callback, selected: Callback) -> u64 {ceiling} {{ {body} }}
             machine call_probe() -> u64 {{ probe(zero, zero) }}"
        );
        let (files, root) = captured(package, &source);
        compile(product(files, root, package, &[]).unwrap(), None)
    };
    let alias = "let alias: Callback = selected; alias()";
    let forwarded = "let first: Callback = selected; let second: Callback = first; forward(second)";
    let arm = "let saved: Callback = selected; transition true { true -> saved(), _ -> 7u64 }";
    check("invokes selected", arm).unwrap();
    check("invokes selected", alias).unwrap();
    let rebound = "mutable slot: Callback = other; slot = selected; forward(slot)";
    for body in ["selected()", alias, forwarded, rebound, arm] {
        let artifact = check("", body).unwrap();
        let module = artifact.semantic_module();
        let probe = module
            .machines
            .iter()
            .find(|machine| machine.contract.parameter_order.len() == 2)
            .unwrap();
        let ceiling = module
            .execution
            .callables
            .machine_envelope(probe.id)
            .unwrap();
        assert_eq!(
            ceiling.invocations,
            [terminal_psi::TerminalCallableInvocation::Parameter(1)]
        );
    }
    check(
        "invokes other",
        "mutable slot: Callback = other; let saved: Callback = slot;
         slot = selected; forward(saved)",
    )
    .unwrap();
    check("invokes other", "let alias: Callback = selected; 7u64").unwrap();
    for body in [alias, forwarded, arm] {
        let errors = check("invokes other", body).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains("invokes")
                    && error.message.contains("parameter 2")),
            "{errors:?}"
        );
    }
}

#[test]
fn a_transition_calls_the_lexical_value_with_its_declared_arguments() {
    let package = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
    let check = |kind: &str, body: &str| {
        let source = format!(
            "data Read = machine(value: u8) -> u8 reaches none;
             machine read(value: bool) -> u8 {{ 0u8 }}
             machine probe(read: {kind}) -> u8 {{ {body} }}"
        );
        let (files, root) = captured(package, &source);
        source_compiler::check(
            product(files, root, package, &[]).unwrap(),
            &mut Default::default(),
        )
    };
    check("Read", "transition true { true -> read(7u8), _ -> 0u8 }").unwrap();
    for (kind, argument) in [("Read", "true"), ("u8", "7u8")] {
        let call = format!("read({argument})");
        let expression = check(kind, &call).unwrap_err();
        let arm = check(
            kind,
            &format!("transition true {{ true -> {call}, _ -> 0u8 }}"),
        )
        .unwrap_err();
        assert_eq!(arm[0].message, expression[0].message);
    }
}

#[test]
fn selected_members_keep_the_callable_type_they_share() {
    let package = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
    let (files, root) = captured(
        package,
        include_str!("../../../../../samples/spec/language/dynamic_trait_dispatch/local/main.omg"),
    );
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();
}

#[test]
fn a_description_for_the_same_name_and_span_in_another_package_is_refused() {
    let text = "machine main() {}";
    let package = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
    let (files, root) = captured(package, text);
    let (other, other_root) = captured(PackageKeyIdentity::from_digest([0x62; 32]).unwrap(), text);
    let start = text.find("main").unwrap();
    let span = Span::new(start, start + "main".len());
    let declaration = RetainedDeclaration::from_source_occurrence(
        other.get(other_root).unwrap().clone(),
        span,
        symbols::SymbolKind::Machine,
    );
    let slot = "linux_x86_64::ProgramEntry";
    let executed = ProductEntryBinding {
        source_span: SourceSpan::new(root, span),
        slot: slot.into(),
        implementation: RootBindingSelection::Described(DescribedProductEntry {
            declaration,
            machine_name: "main".into(),
            slot: slot.into(),
        }),
    };
    let diagnostics =
        compile(product(files, root, package, &[executed]).unwrap(), None).unwrap_err();
    assert!(
        diagnostics[0]
            .message
            .contains("retained declaration is absent or changed"),
        "{diagnostics:?}"
    );
}

#[test]
fn build_reports_each_unbound_import_at_its_authored_span_before_typing() {
    let text = "use first.omg;\nuse second.omg;\nmachine build() -> u8 { |first|::one(); |second|::two(); true }";
    let package = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
    let mut files = SourceMap::default();
    let root = files
        .add_checked_instance(
            "project/build.omg".into(),
            text,
            "project".into(),
            Some(package),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            DependencyScope::Build,
        )
        .source_id;
    let span = |part: &str| {
        let start = text.find(part).unwrap();
        Span::new(start, start + part.len())
    };
    let missing = [
        ("first", span("use first.omg;")),
        ("second", span("use second.omg;")),
    ];
    let stage = source_compiler::BuildStageSource {
        parsed: source_compiler::ParsedStageSources::parse(Arc::new(files), vec![root], vec![])
            .unwrap(),
        build_sources: [root].into(),
        pending_imports: missing
            .iter()
            .map(|(name, import_span)| source_compiler::PendingBuildImport {
                declarations: vec![span("build")],
                source: root,
                span: *import_span,
                target: source_compiler::SourceImportTarget {
                    root: None,
                    path: format!("{name}.omg"),
                    alias: (*name).into(),
                },
            })
            .collect(),
        entry: SourceSpan::new(root, span("build")),
    };
    let Err(errors) = stage.prepare(
        &Default::default(),
        "linux_x86_64",
        None,
        source_compiler::BuildSourceCheck {
            providers: &Default::default(),
            check_entry_file: true,
        },
    ) else {
        panic!("a Build with unbound imports was prepared");
    };
    assert_eq!(errors.len(), missing.len());
    for (error, (name, span)) in errors.iter().zip(missing) {
        assert_eq!(
            error.message,
            format!("no admitted logical file `{name}.omg`")
        );
        assert_eq!(error.source_span, Some(SourceSpan::new(root, span)));
    }
}

fn typed_build(
    files: SourceMap,
    entry: SourceSpan,
) -> Result<Arc<typed_trees::TypedTrees>, Vec<diagnostics::Diagnostic>> {
    let stage = source_compiler::BuildStageSource {
        parsed: source_compiler::ParsedStageSources::parse(
            Arc::new(files),
            vec![entry.source_id],
            vec![],
        )?,
        build_sources: [entry.source_id].into(),
        pending_imports: vec![],
        entry,
    };
    Ok(stage
        .prepare(
            &Default::default(),
            "linux_x86_64",
            None,
            source_compiler::BuildSourceCheck {
                providers: &Default::default(),
                check_entry_file: true,
            },
        )?
        .program)
}

#[test]
fn source_syntax_stores_only_the_complete_parse_and_files() {
    let id = SourceId(5);
    let entry = SourceSpan::new(id, Span::new(8, 13));
    let limits = record_storage::RecordLimits::default();
    let syntax = source_compiler::SourceSyntax::new(id);
    let bytes = record_storage::encode(&syntax, limits).unwrap();
    let body = record_storage::encode(
        &(syntax_trees::SyntaxTrees::new(id), Vec::<()>::new()),
        limits,
    )
    .unwrap();
    assert_eq!(
        bytes.strip_prefix(b"OmegaSourceSyntax5".as_slice()),
        Some(body.as_slice())
    );
    for tag in [
        b"OmegaSourceSyntax1",
        b"OmegaSourceSyntax2",
        b"OmegaSourceSyntax3",
        b"OmegaSourceSyntax4",
    ] {
        let mut former = tag.to_vec();
        former.extend_from_slice(&body);
        let error =
            record_storage::decode::<source_compiler::SourceSyntax>(&former, limits).unwrap_err();
        assert_eq!(error.reason, "unsupported SourceSyntax record format");
    }
    let reopened: source_compiler::SourceSyntax = record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(syntax, reopened);
    for (entry, can_return) in [(None, false), (Some(entry), false), (None, true)] {
        let former = record_storage::encode(
            &(
                syntax_trees::SyntaxTrees::new(id),
                entry,
                can_return,
                Vec::<()>::new(),
            ),
            limits,
        )
        .unwrap();
        let error =
            record_storage::decode::<source_compiler::SourceSyntax>(&former, limits).unwrap_err();
        assert_eq!(error.reason, "unsupported SourceSyntax record format");
    }
}

#[test]
fn typed_trees_check_their_record_format_before_reading_the_forest() {
    let limits = record_storage::RecordLimits::default();
    let typed = typed_trees::TypedTrees::default();
    let bytes = record_storage::encode(&typed, limits).unwrap();
    let restored: typed_trees::TypedTrees = record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(record_storage::encode(&restored, limits).unwrap(), bytes);

    // Former forests begin with counts of excluded selections and parked Build locals.
    // The format check precedes every forest table, even with a nonzero old count.
    for count in [0u64, 1] {
        let former_header = record_storage::encode(&(0u64, count), limits).unwrap();
        let error =
            record_storage::decode::<typed_trees::TypedTrees>(&former_header, limits).unwrap_err();
        assert_eq!(error.reason, "unsupported TypedTrees record format");
    }
    let header = b"OmegaTypedTrees4";
    assert!(bytes.starts_with(header));
    for version in *b"1235" {
        let mut other_format = bytes.clone();
        other_format[header.len() - 1] = version;
        assert_eq!(
            record_storage::decode::<typed_trees::TypedTrees>(&other_format, limits)
                .unwrap_err()
                .reason,
            "unsupported TypedTrees record format",
        );
    }
}

fn publish_build(
    files: SourceMap,
    entry: SourceSpan,
    package: PackageKeyIdentity,
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    let typed = typed_build(files, entry)?;
    let machine = typed
        .machines()
        .iter()
        .find(|machine| typed.symbols.symbol_source_span(machine.symbol) == Some(entry))
        .expect("the parsed Build contains the selected machine");
    let judged = source_compiler::CheckedBuildInvocation::judge(
        &typed,
        machine.symbol,
        &[Some(package)],
        None,
        None,
        &Default::default(),
    )
    .map_err(|failure| failure.diagnostics)?;
    judged
        .invocation
        .prepare_publication()?
        .publish()
        .map(|_| ())
}

#[test]
fn build_and_product_check_the_return_value_before_publication() {
    let package = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
    for (returned, satisfies_contract) in [("7u32", true), ("8u32", false)] {
        let text = format!("machine build() -> u32 ensures result == 7u32 {{ {returned} }}");
        let (mut files, root) = captured(package, &text);
        let build = files
            .add_checked_instance(
                "project/build.omg".into(),
                text.as_str(),
                "project".into(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let start = text.find("build").unwrap();
        let entry = SourceSpan::new(build, Span::new(start, start + "build".len()));
        let product = compile(product(files.clone(), root, package, &[]).unwrap(), None);
        let invocation = publish_build(files, entry, package);

        for (source, result) in [(root, product.map(|_| ())), (build, invocation)] {
            if satisfies_contract {
                result.unwrap();
                continue;
            }
            let errors = result.expect_err("returning 8 breaks the promise to return 7");
            let diagnostic = errors
                .iter()
                .find(|row| row.message.contains("ensures"))
                .unwrap_or_else(|| panic!("expected an unproved ensures clause: {errors:?}"));
            assert_eq!(
                diagnostic.stage,
                Some(diagnostics::DiagnosticStage::Checking)
            );
            let start = text.rfind(returned).unwrap();
            let span = Span::new(start, start + returned.len());
            assert_eq!(diagnostic.source_span, Some(SourceSpan::new(source, span)));
        }
    }
}

#[test]
fn a_build_activation_rejoins_its_authored_machine_in_the_selected_package() {
    let package = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
    let (mut files, root) = captured(package, "machine main() {}");
    let build = files
        .add_checked_instance(
            "product/build.omg".into(),
            "machine build() {}",
            "product".into(),
            Some(package),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            DependencyScope::Build,
        )
        .source_id;
    let declaration = RetainedDeclaration::from_retained_parts(
        files.get(build).unwrap().clone(),
        Span::new(8, 13),
        symbols::SymbolKind::Machine,
    )
    .unwrap();
    let mut stage = product(files.clone(), root, package, &[]).unwrap();
    stage.product.policy.activation = Some(&declaration);
    compile(stage, None).unwrap();

    let mut changed = declaration.source().clone();
    changed.package_identity = Some(PackageKeyIdentity::from_digest([0x62; 32]).unwrap());
    let foreign =
        RetainedDeclaration::from_retained_parts(changed, declaration.span(), declaration.kind())
            .unwrap();
    let mut stage = product(files, root, package, &[]).unwrap();
    stage.product.policy.activation = Some(&foreign);
    let diagnostics = compile(stage, None).unwrap_err();
    assert!(
        diagnostics[0]
            .message
            .contains("retained declaration is absent or changed"),
        "{diagnostics:?}"
    );
}

#[test]
fn publication_checks_the_same_grammar_in_root_and_imported_files() {
    let main = "use kit/values.omg as kit;
        machine main() -> u32 {
            transition true { true -> |kit|::answer(), false -> 0u32 }
        }";
    let helper = "machine id<T>(x: T) -> T { x }
        public machine answer() -> u32 {
            match true { true -> id::<u32>(7u32), false -> 0u32 }
        }";
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    let publish = |main: &str, helper: &str| {
        let (mut files, root) = captured(package, main);
        let dependency = files
            .add_checked_instance(
                "product/kit/values.omg".into(),
                helper,
                "product".into(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let mut stage = product(files, root, package, &[])?;
        stage.parsed.roots.push(dependency);
        stage
            .parsed
            .imports
            .push(SourceScopedTopLevelBinding::file_import(
                root, dependency, "kit",
            ));
        compile(stage, None)
    };

    assert!(!publish(main, helper).unwrap().to_bytes().is_empty());
    for (main, helper, expected) in [
        (
            main.to_owned(),
            format!("module kit;\n{helper}"),
            "`module` headers",
        ),
        (
            main.to_owned(),
            helper.replace("id::<u32>", "id<u32>"),
            "comparison",
        ),
        (
            main.to_owned(),
            helper.replace("7u32),", "7u32)"),
            "between arms",
        ),
        (
            main.replace("answer(),", "answer()"),
            helper.to_owned(),
            "between arms",
        ),
    ] {
        let diagnostics = publish(&main, &helper).unwrap_err();
        assert!(
            diagnostics.iter().any(|d| d.message.contains(expected)),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn an_open_array_prepares_its_applied_element_type() {
    let source = "
        data Leaf<const N: u64> { index: u64; }
        data Group<const M: u64, const N: u64> { items: [Leaf<N>; M]; }
        machine inspect<const Rows: u64, const Bound: u64>(group: @Group<Rows, Bound>) {}
        machine main() {}
    ";
    let package = PackageKeyIdentity::from_digest([0x45; 32]).unwrap();
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None)
        .expect("a symbolic array extent must retain its element's applied declaration");
}

#[test]
fn an_erased_array_argument_still_requires_an_integer_extent() {
    let package = PackageKeyIdentity::from_digest([0x45; 32]).unwrap();
    let compile_source = |declarations: &str, formals: &str, extent: &str| {
        let text = format!(
            "data Word {{ bits: u32; }} data Plain<T> = Word;
            {declarations}
            machine f{formals}(v: Plain<[u8; {extent}]>) -> Word {{ v }}"
        );
        let (files, root) = captured(package, &text);
        source_compiler::check(
            product(files, root, package, &[]).unwrap(),
            &mut Default::default(),
        )
    };

    for (declarations, formals, extent) in [
        ("", "", "3"),
        ("const N: u8 = 3u8;", "", "N"),
        ("machine size() -> u8 { 3u8 }", "", "size()"),
        ("", "<const N: u8>", "N"),
        ("data Width = u8;", "<const N: Width>", "N"),
    ] {
        compile_source(declarations, formals, extent).unwrap();
    }
    for (declarations, formals, extent) in [
        ("", "", "false"),
        ("machine size() -> bool { false }", "", "size()"),
        ("", "<const N: bool>", "N"),
        ("data Flag = bool;", "<const N: Flag>", "N"),
    ] {
        let diagnostics = compile_source(declarations, formals, extent).unwrap_err();
        assert!(
            diagnostics.iter().any(|diagnostic| diagnostic
                .message
                .contains("a fixed-array extent requires an integer, found `bool`")),
            "{diagnostics:?}"
        );
    }
}

/// A constant computed by a call gives an array its length, and the public
/// compiler checks that length where another machine requires a different
/// one. `|east|::N` and `|west|::N` share a last name, so each case also fails if
/// an extent took the other module's value.
///
/// `wiki/spec/language/constants.md`, "Evaluation": "A constant position
/// requests semantic evaluation." The handoffs this program crosses are
/// tested one stage at a time in
/// `pipeline/04_typed-trees-to-prepared-typed-trees/tests/computed_array_extents.rs`
/// and `pipeline/05_prepared-typed-trees-to-lowered-program/tests/preparation/prepared_array_extents.rs`.
#[test]
fn a_computed_array_extent_is_refused_where_another_length_is_required() {
    let main = r"use east/value.omg as east;
use west/value.omg as west;
machine pair(values: @[u8; 2]) -> u8 { values[0u64] }
machine triple(values: @[u8; 3]) -> u8 { values[0u64] }
machine choose(values: @[u8; |east|::N]) -> u8 { pair(values) }
machine other(values: @[u8; |west|::N]) -> u8 { triple(values) }";
    let package = PackageKeyIdentity::from_digest([0x58; 32]).unwrap();
    let publish = |east: u64, west: u64| {
        let (mut files, root) = captured(package, main);
        let mut modules = Vec::new();
        for (path, value) in [
            ("product/east/value.omg", east),
            ("product/west/value.omg", west),
        ] {
            let text = format!(
                "public const N: u64 = extent();
                machine extent() -> u64 {{ {value}u64 }}"
            );
            modules.push(
                files
                    .add_checked_instance(
                        path.into(),
                        text.as_str(),
                        "product".into(),
                        Some(package),
                        SourceOrigin::User,
                        SourceResolutionStratum::Base,
                        DependencyScope::Product,
                    )
                    .source_id,
            );
        }
        let mut stage = product(files, root, package, &[]).unwrap();
        stage.parsed.roots.extend(modules);
        (root, compile(stage, None))
    };

    // `choose` passes `|east|::N` bytes where two are required, and `other`
    // passes `|west|::N` bytes where three are required.
    assert!(!publish(2, 3).1.unwrap().to_bytes().is_empty());
    for (east, west, machine, wanted, supplied) in [(3, 3, "choose", 2, 3), (2, 2, "other", 3, 2)] {
        let (root, published) = publish(east, west);
        let diagnostics = published.unwrap_err();
        let [refusal] = diagnostics.as_slice() else {
            panic!("expected one refusal, found {diagnostics:?}")
        };
        assert_eq!(
            refusal.message,
            format!(
                "the parameter it is passed for expects an array with {wanted} elements \
                 but the supplied array has {supplied} while reading the body of `{machine}`"
            )
        );
        // The refusal points at the argument: the `values` passed on.
        let declaration = main.find(&format!("machine {machine}(")).unwrap();
        let argument = declaration + main[declaration..].find("(values) }").unwrap() + 1;
        assert_eq!(
            refusal.source_span,
            Some(SourceSpan {
                source_id: root,
                span: Span {
                    start: argument,
                    end: argument + "values".len(),
                },
            }),
            "{refusal:?}"
        );
    }
}

#[test]
fn a_generic_record_field_uses_the_product_of_its_const_arguments() {
    let source = r"
        public data Matrix<const Rows: u64, const Columns: u64> [copy]
        requires Rows >= 1 && Rows <= 4 && Columns >= 1 && Columns <= 4 {
            values: [u64; Rows * Columns];
        }
        machine six(values: @[u64; 6]) -> u64 { values.length }
        machine read(matrix: @Matrix<2, 3>) -> u64 { six(@matrix.values) }
        machine main() { let matrix: Matrix<2, 3>; _ = read(@matrix); }
    ";
    let publish = |text: &str| {
        let package = PackageKeyIdentity::from_digest([0xd2; 32]).unwrap();
        let (files, root) = captured(package, text);
        compile(product(files, root, package, &[]).unwrap(), None)
    };
    assert!(!publish(source).unwrap().to_bytes().is_empty());
    let errors = publish(&source.replace("[u64; 6]", "[u64; 5]")).unwrap_err();
    let [error] = errors.as_slice() else {
        panic!("expected one length mismatch, found {errors:?}");
    };
    assert_eq!(
        error.message,
        "the parameter it is passed for expects an array with 5 elements \
         but the supplied array has 6 while reading the body of `read`"
    );

    let narrow = r"
        public data Sized<const Left: u8, const Right: u8> [copy] {
            contents: [u8; Left * Right];
        }
        machine length(values: @[u8; 240]) -> u64 { values.length }
        machine width(value: @Sized<LEFT, RIGHT>) -> u64 { length(@value.contents) }
        machine main() { let value: Sized<LEFT, RIGHT>; _ = width(@value); }
    ";
    for suffix in ["", "u8"] {
        let sized = |left| {
            narrow
                .replace("LEFT", &format!("{left}{suffix}"))
                .replace("RIGHT", &format!("16{suffix}"))
        };
        assert!(!publish(&sized(15)).unwrap().to_bytes().is_empty());
        let errors = publish(&sized(16)).unwrap_err();
        assert!(
            errors.iter().any(|error| {
                error.message.contains("computed array extent")
                    && error.message.contains("overflow `u8`")
            }),
            "{errors:?}"
        );
    }
}

#[test]
fn a_generic_matrix_read_uses_both_dimensions_of_the_field() {
    let source = r"
        data Matrix<const Rows: u64, const Columns: u64> [copy]
        requires Rows >= 1 && Rows <= 4 && Columns >= 1 && Columns <= 4 {
            values: [u64; Rows * Columns];
        }
        machine cell<const R: u64, const C: u64>(matrix: @Matrix<R, C>, row: u64, column: u64) -> u64
        requires R >= 1 && R <= 4, C >= 1 && C <= 4, row < R, column < C {
            matrix.values[row * C + column]
        }
        machine main() {
            let matrix: Matrix<2, 3>;
            _ = cell::<2, 3>(@matrix, 1, 2);
        }
    ";
    let publish = |source: &str| {
        let package = PackageKeyIdentity::from_digest([0xd2; 32]).unwrap();
        let (files, root) = captured(package, source);
        compile(product(files, root, package, &[]).unwrap(), None)
    };
    assert!(!publish(source).unwrap().to_bytes().is_empty());
    for (guard, weakened) in [("row < R", "row <= R"), ("column < C", "column <= C")] {
        let unchecked = source.replace(guard, weakened);
        let errors = publish(&unchecked).unwrap_err();
        assert!(
            errors.iter().any(|error| error
                .message
                .contains("cannot prove index is within length 6")
                && error.message.contains("machine `cell`")),
            "{errors:?}"
        );
    }
}

#[test]
fn parser_output_must_cover_the_exact_captured_files() {
    let package = PackageKeyIdentity::from_digest([0x73; 32]).unwrap();
    let original = "machine main() -> u32 { 3 }";
    let (files, root) = captured(package, original);

    let mut edited = product_raw(files.clone(), root, package, &[]).unwrap();
    let (replacement, _) = captured(package, "machine main() -> u32 { 4 }");
    edited.parsed.files = Arc::new(replacement);
    let errors = compile(edited, None).unwrap_err();
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("does not match its selected source occurrence")),
        "{errors:?}"
    );

    let mut missing = product_raw(files.clone(), root, package, &[]).unwrap();
    let mut expanded = files;
    capture_file(
        &mut expanded,
        "product",
        package,
        "extra.omg",
        "data Extra {}",
    );
    missing.parsed.files = Arc::new(expanded);
    let errors = compile(missing, None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("missing from the parsed stage")),
        "{errors:?}"
    );
}

#[test]
fn a_published_machine_address_follows_its_logical_file_across_checkouts() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    let address = |checkout: &str, filename: &str| {
        let mut files = SourceMap::default();
        let root = capture_file(
            &mut files,
            checkout,
            package,
            filename,
            "public machine read() -> u8 reaches none { 7u8 }",
        );
        let artifact = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
        let reopened =
            terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap();
        let module = reopened.semantic_module();
        let [machine] = module.machines.as_slice() else {
            panic!("expected one public machine");
        };
        let declaration = machine.contract.declaration.as_ref().unwrap();
        module
            .identities
            .text(declaration.machine.identity())
            .unwrap()
            .to_owned()
    };
    let original = address("first-checkout", "io/current.omg");
    assert_eq!(original, address("second-checkout", "io/current.omg"));
    assert_ne!(original, address("first-checkout", "archive/current.omg"));
    assert_ne!(original, address("first-checkout", "io/previous.omg"));
}

#[test]
fn a_file_qualifier_selects_its_own_sources_declarations() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    let (mut files, root) = captured(package, "machine value() -> u8 { |cell|::read() }");
    let bytes = capture_file(
        &mut files,
        "product",
        package,
        "source-files/bytes.omg",
        "machine read() -> u8 { 7u8 }",
    );
    let flags = capture_file(
        &mut files,
        "product",
        package,
        "source-files/flags.omg",
        "machine read() -> bool { true }",
    );
    let make = |selected: Option<SourceId>| {
        let mut stage = product(files.clone(), root, package, &[]).unwrap();
        stage.parsed.roots.extend([bytes, flags]);
        stage.parsed.imports.extend(
            selected.map(|source| SourceScopedTopLevelBinding::file_import(root, source, "cell")),
        );
        compile(stage, None)
    };
    make(Some(bytes)).expect("the selected file returns a byte");
    let wrong = make(Some(flags)).unwrap_err();
    assert!(
        wrong.iter().any(|d| d.message.contains("bool")),
        "{wrong:?}"
    );
    let missing = make(None).unwrap_err();
    assert!(
        missing.iter().any(|d| d.message.contains("read")),
        "{missing:?}"
    );
}

#[test]
fn file_imports_neither_bind_bare_names_nor_reexport_imports() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    for (call, wants_alias) in [
        ("read()", false),
        ("read()", true),
        ("|middle|::read()", true),
    ] {
        let (mut files, root) = captured(package, &format!("machine value() -> u8 {{ {call} }}"));
        let helper = capture_file(
            &mut files,
            "product",
            package,
            "helper.omg",
            "machine read() -> u8 { 7u8 }",
        );
        let middle = capture_file(
            &mut files,
            "product",
            package,
            "middle.omg",
            "machine relay() -> u8 { |leaf|::read() }",
        );
        let mut stage = product(files, root, package, &[]).unwrap();
        stage.parsed.roots.extend([helper, middle]);
        stage
            .parsed
            .imports
            .push(SourceScopedTopLevelBinding::file_import(
                middle, helper, "leaf",
            ));
        if wants_alias {
            let imported = if call.starts_with('|') {
                middle
            } else {
                helper
            };
            stage
                .parsed
                .imports
                .push(SourceScopedTopLevelBinding::file_import(
                    root, imported, "middle",
                ));
        }
        let errors = compile(stage, None).expect_err("read is outside the selected file");
        assert!(
            errors.iter().any(|d| d.message.contains("read")),
            "{errors:?}"
        );
    }
}

#[test]
fn file_qualifiers_respect_foreign_declaration_visibility() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    let dependency = PackageKeyIdentity::from_digest([0x64; 32]).unwrap();
    for (source, direct, refusal) in [
        ("public machine read() -> u8 { 7u8 }", true, None),
        ("public machine read() -> u8 { 7u8 }", false, Some("direct")),
        ("machine read() -> u8 { 7u8 }", true, Some("private")),
    ] {
        let (mut files, root) = captured(package, "machine value() -> u8 { |leaf|::read() }");
        let helper = capture_file(&mut files, "dependency", dependency, "helper.omg", source);
        let mut stage = product(files, root, package, &[]).unwrap();
        stage.product.declaration_scope =
            Some(Arc::new(ProductDeclarationScope::from_direct_dependencies(
                &[package, dependency],
                direct.then_some((package, dependency)),
            )));
        stage.parsed.roots.push(helper);
        stage
            .parsed
            .imports
            .push(SourceScopedTopLevelBinding::file_import(
                root, helper, "leaf",
            ));
        let actual = compile(stage, None);
        if let Some(refusal) = refusal {
            let errors = actual.expect_err("loading a file cannot grant extra authority");
            assert!(
                errors.iter().any(|d| d.message.contains(refusal)),
                "{errors:?}"
            );
        } else {
            actual.expect("the direct dependency exposes its public machine");
        }
    }
}

#[test]
fn a_static_case_in_a_file_uses_the_type_even_when_a_parameter_has_its_name() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    for (second, complete) in [(", cell::Supplied -> 9u8", true), ("", false)] {
        let source = format!(
            "data cell {{ case Stored; case Supplied; }}
            machine value(cell: u8, kind: cell) -> u8 {{
                transition kind {{ cell::Stored -> cell{second} }}
            }}"
        );
        let (files, root) = captured(package, &source);
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if complete {
            result.expect("the declared cases exhaust the type");
        } else {
            let errors = result.expect_err("Supplied remains possible");
            assert!(
                errors.iter().any(|d| d.message.contains("cell::Supplied")),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn a_fixed_carrier_keeps_its_indexed_domain_under_both_local_spellings() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    for (domain, refusal) in [
        ("Occupied<Word, Other>", None),
        ("Tag::Occupied<Word, Other>", None),
        (
            "Word::Occupied<Word, Other>",
            Some("no domain of that name is visible"),
        ),
        ("Tag::Occupied<Word>", Some("expected 2, received 1")),
    ] {
        let source = format!(
            "data Tag {{}} data Word {{}} data Other {{}}
             domain<P, T> Tag::Occupied<P, T>;
             machine carry(value: Tag in {domain}) -> Tag in {domain} {{ value }}"
        );
        let (files, root) = captured(package, &source);
        let result = source_compiler::check(
            product(files, root, package, &[]).unwrap(),
            &mut Default::default(),
        );
        if let Some(refusal) = refusal {
            let errors = result.expect_err("the written carrier and indices must match");
            assert!(
                errors.iter().any(|error| error.message.contains(refusal)),
                "{domain}: {errors:?}"
            );
        } else {
            result.unwrap_or_else(|errors| panic!("{domain}: {errors:?}"));
        }
    }
}

#[test]
fn executable_membership_selects_domains_on_an_eligible_operand() {
    let package = PackageKeyIdentity::from_digest([0x73; 32]).unwrap();
    for (parameter, tested, refusal) in [
        ("Word in Placed", "Op", None),
        ("Word in Other", "Op", None),
        ("Word in Placed & Placed::Op", "Op", None),
        ("Word in Placed & Other", "Placed::Op", None),
        ("Word in Placed & Other", "Op", Some("ambiguous domain")),
        ("Word", "Op", Some("no visible domain")),
        ("Word in Other", "Placed::Op", Some("requires membership")),
        ("Parcel", "Word::Placed", Some("requires carrier")),
    ] {
        let source = format!(
            "data Word {{ bits: u32; }}
             data Parcel {{ bits: u32; }}
             domain Word::Placed;
             domain Word::Other;
             data Placed = Word in Word::Placed;
             data Other = Word in Word::Other;
             domain Placed::Op;
             domain Other::Op;
             machine test(x: {parameter}) -> bool {{ x in {tested} }}"
        );
        let (files, root) = captured(package, &source);
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if let Some(reason) = refusal {
            let errors = result.expect_err("the operand must select one applicable domain");
            assert!(
                errors.iter().any(|error| error.message.contains(reason)),
                "{errors:?}"
            );
        } else {
            result.expect("the selected domain accepts this operand");
        }
    }
}

#[test]
fn a_cast_in_a_membership_operand_must_establish_its_domain() {
    let package = PackageKeyIdentity::from_digest([0x74; 32]).unwrap();
    for (requirement, proved) in [("", true), ("requires self.bits > 0u32", false)] {
        let source = format!(
            "data Word {{ bits: u32; }}
             domain Word::Placed {requirement};
             domain Word::Other;
             data Placed = Word in Word::Placed;
             data Other = Word in Word::Other;
             domain Placed::Op;
             domain Other::Op;
             machine test(x: Word) -> bool {{ (x as +Placed) in Op }}"
        );
        let (files, root) = captured(package, &source);
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if proved {
            result.expect("select Op on the completed cast");
        } else {
            let errors = result.expect_err("an empty Op predicate cannot erase an unproved cast");
            assert!(
                errors
                    .iter()
                    .any(|error| error.message.contains("cannot prove")
                        && error.message.contains("Word::Placed")),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn scalar_predicates_read_self_on_their_own_carrier() {
    let package = PackageKeyIdentity::from_digest([0x75; 32]).unwrap();
    for (body, refusal) in [
        ("x in Positive::Small", None),
        ("x > 0u32", Some("requires unqualified operands")),
    ] {
        let source = format!(
            "domain u32::Positive requires self > 0u32;
             domain u32::Positive::Small requires self < 10u32;
             domain u32::Tag;
             machine test(x: u32 in Positive & Tag) -> bool {{ {body} }}"
        );
        let (files, root) = captured(package, &source);
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if let Some(reason) = refusal {
            let errors = result.expect_err("ordinary source still needs its declared operator");
            assert!(
                errors.iter().any(|error| error.message.contains(reason)),
                "{errors:?}"
            );
        } else {
            result.expect("each predicate checks the completed integer at its declared carrier");
        }
    }
}

#[test]
fn an_indexed_domain_retains_the_members_of_its_applied_carrier() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    for (input_domain, returned_index, domain_index, refusal) in [
        (
            " in Live<Placed, Word>",
            "Word in Word::Placed",
            "Placed",
            None,
        ),
        (
            " in Segment::Live<Placed, Word>",
            "Word in Word::Placed",
            "Placed",
            None,
        ),
        (
            "",
            "Word in Word::Placed",
            "Placed",
            Some("carries no domain"),
        ),
        (
            " in Live<Placed, Word>",
            "Word in Word::Other",
            "Word in Word::Other",
            Some("but this value carries"),
        ),
        (
            " in Live<Placed, Word>",
            "Placed",
            "Word in Word::Other",
            Some("does not apply to type"),
        ),
    ] {
        let source = format!(
            "data Word {{ bits: u64; }}
             domain Word::Placed;
             domain Word::Other;
             data Placed = Word in Word::Placed;
             data Segment<P, T> [linear] {{ value: T; }}
             domain<P, T> Segment<P, T>::Live<P, T>;
             data Second<P, T> {{ value: T; }}
             domain<P, T> Second<P, T>::Live<P, T>;
             machine carry(value: Segment<Placed, Word>{input_domain})
                 -> Segment<{returned_index}, Word> in Live<{domain_index}, Word> {{ value }}"
        );
        let (files, root) = captured(package, &source);
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if let Some(refusal) = refusal {
            let errors = result.expect_err("returning the segment must preserve its domain");
            assert!(
                errors.iter().any(|error| error.message.contains(refusal)),
                "{errors:?}"
            );
        } else {
            let program =
                result.expect("the alias and expanded index describe the same live segment");
            let bytes = program.to_bytes();
            let received = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
            assert_eq!(received.to_bytes(), bytes);
        }
    }
}

#[test]
fn an_owned_move_preserves_declared_whole_and_field_domains() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    let (files, root) = captured(
        package,
        "
        data Word { bits: u64; }
        domain Word::Placed;
        data Parcel [linear] { marked: Word in Word::Placed; plain: Word; }
        domain Parcel::Ready;
        machine carry(p: Parcel in Parcel::Ready) -> Parcel in Parcel::Ready { p }
        machine main() {}
    ",
    );
    let bytes = compile(product(files, root, package, &[]).unwrap(), None)
        .unwrap()
        .to_bytes();
    let received = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();

    for whole in [true, false] {
        let mut module = received.semantic_module().clone();
        let moved = module
            .machines
            .iter_mut()
            .flat_map(|machine| &mut machine.blocks)
            .flat_map(|block| &mut block.operations)
            .find_map(|operation| match (&operation.kind, &mut operation.result) {
                (
                    terminal_psi::OperationKind::MoveStructuralValue { .. },
                    terminal_psi::OperationResult::Structural(result),
                ) => Some(result),
                _ => None,
            })
            .expect("carry moves the whole parcel");
        if whole {
            assert!(moved.qualifications.pop().is_some());
        } else {
            assert_eq!(
                moved.projected_qualifications.len(),
                1,
                "only marked declares Placed"
            );
            moved.projected_qualifications.clear();
        }
        let forged = terminal_codec::encode_module(&module).unwrap();
        let refusal = terminal_codec::decode_module(&forged).unwrap_err();
        assert!(
            refusal
                .to_string()
                .contains("owned value transfer loses source memberships")
        );
    }
}

#[test]
fn a_domain_on_a_qualified_alias_preserves_both_qualifications() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    for (input, carries_stored) in [("Kept", true), ("Segment<Placed, Word>", false)] {
        let source = format!(
            "data Word {{ bits: u64; }}
             domain Word::Placed;
             data Placed = Word in Word::Placed;
             data Segment<P, T> [linear] {{ value: T; }}
             domain<P, T> Segment<P, T>::Stored<P, T>;
             domain<P, T> Segment<P, T>::Live<P, T>;
             data Kept = Segment<Placed, Word> in Stored<Placed, Word>;
             machine carry(x: {input} in Live<Placed, Word>)
                 -> Kept in Live<Placed, Word> {{ x }}"
        );
        let (files, root) = captured(package, &source);
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if carries_stored {
            let bytes = result
                .expect("Live qualifies the carrier of the already stored segment")
                .to_bytes();
            let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
            assert_eq!(reopened.to_bytes(), bytes);
        } else {
            let errors = result.expect_err("Live alone does not establish Stored");
            assert!(
                errors.iter().any(|error| {
                    error.message.contains("machine's result declares")
                        && error.message.contains("Stored")
                }),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn transparent_aliases_check_their_const_arguments_even_when_expansion_erases_them() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    let declarations = "data Buffer<T, const N: u64> { items: [T; N]; }
        data ByteBuffer<const Capacity: u64> = Buffer<u8, Capacity>;
        data Word { bits: u32; }
        data Plain<const N: u8> = Word;";
    for (source, refusal) in [
        (
            "machine f(x: ByteBuffer<2 + 2>) -> Buffer<u8, 4> { x }",
            None,
        ),
        ("machine f(x: Plain<2>) -> Word { x }", None),
        (
            "data Broken<const N: u8> = Buffer<u8, N>; machine f() {}",
            Some("declared carrier differs"),
        ),
        ("machine f(x: Plain<2u16>) {}", Some("must be a `u8`")),
        (
            "machine f(x: Plain<u16>) {}",
            Some("requires a static value"),
        ),
        (
            "machine f(v: u8, x: Plain<v>) {}",
            Some("requires a static value"),
        ),
        (
            "machine missing() -> u8 crashes Trap { crash Trap; } machine f(x: Plain<missing()>) {}",
            Some("checked Trap crash route can occur"),
        ),
    ] {
        let (files, root) = captured(package, &format!("{declarations} {source}"));
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if let Some(refusal) = refusal {
            let errors = result.expect_err(source);
            assert!(
                errors.iter().any(|error| error.message.contains(refusal)),
                "{errors:?}"
            );
        } else {
            result.expect(source);
        }
    }
}

#[test]
fn an_indexed_parameter_and_its_entry_contract_use_the_same_constant() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    for domain in [
        "domain<const N: u8> Word::Slot<N>;",
        "domain<T, const N: u8> T::Slot<N>;",
    ] {
        let declarations = format!(
            "data Word {{ bits: u32; }} {domain} data Slotted<const N: u8> = Word in Slot<N>;"
        );
        for (body, refusal) in [
            (
                "machine f(v: Slotted<1 + 1>) -> Word in Slot<2> { v }",
                None,
            ),
            ("machine f(v: Word in Slot<2>) -> Slotted<2> { v }", None),
            ("machine f(v: @Slotted<2>) -> u32 { v.bits }", None),
            (
                "machine f(v: Slotted<2>) -> Word in Slot<3> { v }",
                Some("machine's result declares"),
            ),
        ] {
            let (files, root) = captured(package, &format!("{declarations} {body}"));
            let result = compile(product(files, root, package, &[]).unwrap(), None);
            if let Some(refusal) = refusal {
                let errors = result.expect_err(body);
                assert!(
                    errors.iter().any(|error| error.message.contains(refusal)),
                    "{errors:?}"
                );
            } else {
                result.expect(body);
            }
        }
    }
}

#[test]
fn a_data_type_parameter_rejects_a_value_even_if_expansion_discards_it() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    let declarations = "data Word { bits: u32; }
        data Pair<A, B> { first: A; second: B; }
        data Phantom<T> { marker: u8; }
        data Plain<T> = Word;";
    for (body, bad_parameter) in [
        ("machine f(v: Plain<Pair<1, u8>>) -> Word { v }", Some("A")),
        ("machine f(v: Plain<Phantom<1>>) -> Word { v }", Some("T")),
        ("machine f(v: Phantom<1>) -> u8 { v.marker }", Some("T")),
        ("machine f(v: Plain<Pair<u8, u8>>) -> Word { v }", None),
        (
            "data Wrap<T> { item: Phantom<T>; } machine f(v: Wrap<u8>) -> u8 { v.item.marker }",
            None,
        ),
    ] {
        let (files, root) = captured(package, &format!("{declarations} {body}"));
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if let Some(binder) = bad_parameter {
            let errors = result.expect_err(body);
            assert!(
                errors.iter().any(|error| error
                    .message
                    .contains(&format!("data type argument for `{binder}`"))
                    && error.message.contains("supplied a value")),
                "{errors:?}"
            );
        } else {
            result.expect(body);
        }
    }
}

#[test]
fn a_type_argument_supplies_its_own_declarations_full_arity() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    let declarations = "data Word { bits: u32; }
        data Pair<A, B> { first: A; second: B; }
        data Loan<'r> { item: @'r u8; }
        data Plain<T> = Word;";
    for (argument, missing) in [
        ("Pair", Some("Pair")),
        ("u8<u16>", Some("u8")),
        ("@Pair", Some("Pair")),
        ("Pair<u8, Pair>", Some("Pair")),
        ("[Pair<u8<u16>, u8>]", Some("u8")),
        ("Loan", Some("Loan")),
        ("Loan<'r>", None),
        ("Pair<u8, Pair<u8, u16>>", None),
    ] {
        let source = format!("{declarations} machine f<'r>(v: Plain<{argument}>) -> Word {{ v }}");
        let (files, root) = captured(package, &source);
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if let Some(name) = missing {
            let errors = result.expect_err(&source);
            let expected = format!("type argument `{name}` has the wrong arity");
            assert!(
                errors.iter().any(|error| error.message.contains(&expected)),
                "{errors:?}"
            );
        } else {
            result.expect(&source);
        }
    }
}

#[test]
fn an_erased_type_argument_keeps_its_supplying_lifetime_scope() {
    let package = PackageKeyIdentity::from_digest([0x69; 32]).unwrap();
    let declarations = "data Word { bits: u32; }
        data Loan<'r> { item: @'r u8; }
        data Pair<A, B> { first: A; second: B; }
        data Plain<T> = Word;
        data Forward<'element> = Plain<Loan<'element>>;
        machine unrelated<'other>(v: @'other u8) -> u8 { 1 }";
    for (argument, valid) in [
        ("Loan<'caller>", true),
        ("Forward<'caller>", true),
        ("Pair<@'caller u8, Loan<'caller>>", true),
        ("@u8", true),
        ("Loan<'other>", false),
        ("@'other mutable u8", false),
        ("[@'other u8; 2]", false),
        ("Pair<u8, Loan<'other>>", false),
    ] {
        let source =
            format!("{declarations} machine f<'caller>(v: Plain<{argument}>) -> Word {{ v }}");
        let (files, root) = captured(package, &source);
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if valid {
            result.expect(&source);
        } else {
            let diagnostics = result.expect_err(&source);
            assert!(
                diagnostics.iter().any(|error| error.message.contains(
                    "lifetime argument `'other` must name a lifetime in its supplying declaration"
                )),
                "{diagnostics:?}",
            );
        }
    }
}

#[test]
fn competing_domain_families_use_the_qualifications_on_each_side() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    let declarations = "data Word { bits: u32; }
        domain<T> Word::Mark<T>;
        data Left = Word in Mark<u16>;
        data Right = Word in Mark<u32>;
        domain<T> Left::Op<T>;
        domain<T> Right::Op<T>;
        domain<const N: u8> Word::Slot<N>;
        data Input = Word in Slot<2>;
        data Output = Word in Slot<3>;
        domain Input::Ready;
        domain Output::Ready;";
    for (machine, refusal) in [
        (
            "machine f(x: Word in Op<u8> & Mark<u16>) -> Left in Left::Op<u8> { x }",
            None,
        ),
        (
            "machine f(x: Word in Mark<u32> & Op<u8>) -> Right in Right::Op<u8> { x }",
            None,
        ),
        (
            "machine f(x: Left in Left::Op<u8>) -> Word in Mark<u16> & Mark<u32> & Left::Op<u8> {
                x as =Mark<u16> +Mark<u32> =Op<u8>
             }",
            None,
        ),
        (
            "machine f(x: Word) -> Input in Input::Ready { x as +Ready +Slot<1 + 1> }",
            None,
        ),
        (
            "machine f(x: Word) -> Output in Output::Ready { x as +Slot<3u8> +Ready }",
            None,
        ),
        (
            "machine f(x: Word) -> Input in Input::Ready { x as +Slot<3> +Ready }",
            Some("this value's type carries"),
        ),
        (
            "machine f(x: Word) -> Input in Input::Ready { x as +Slot<2u16> +Ready }",
            Some("must be a `u8`"),
        ),
        ("machine f(x: Left) requires x in Op<u8> {}", None),
        ("machine f(x: Right) requires x in Op<u8> {}", None),
        (
            "machine f(x: Word in Mark<u16> & Mark<u32>) requires x in Op<u8> {}",
            Some("ambiguous domain `Op`"),
        ),
        (
            "machine f(x: Word in Mark<u16> & Mark<u32> & Op<u8>) {}",
            Some("ambiguous domain `Op`"),
        ),
        (
            "machine f(x: Word in Mark<u64> & Op<u8>) {}",
            Some("no visible domain `Op` accepts the qualifications"),
        ),
    ] {
        let (files, root) = captured(package, &format!("{declarations} {machine}"));
        let result = compile(product(files, root, package, &[]).unwrap(), None);
        if let Some(refusal) = refusal {
            let errors = result.expect_err(machine);
            assert!(
                errors.iter().any(|error| error.message.contains(refusal)),
                "{errors:?}"
            );
        } else {
            result.expect(machine);
        }
    }
}

#[test]
fn an_applied_carrier_domain_is_exposed_by_its_declaring_file() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    for (name, visible) in [
        ("|parts|::Segment::Live", true),
        ("|parts|::Word::Live", false),
        ("Live", false),
    ] {
        let qualified = format!("|parts|::Segment<Word> in {name}<Word>");
        let source =
            format!("data Word {{}} machine carry(value: {qualified}) -> {qualified} {{ value }}");
        let (mut files, root) = captured(package, &source);
        let parts = capture_file(
            &mut files,
            "product",
            package,
            "parts.omg",
            "public data Segment<T> { value: T; } public domain<T> Segment<T>::Live<T>;",
        );
        let mut stage = product(files, root, package, &[]).unwrap();
        stage.parsed.roots.push(parts);
        stage
            .parsed
            .imports
            .push(SourceScopedTopLevelBinding::file_import(
                root, parts, "parts",
            ));
        let result = compile(stage, None);
        if visible {
            result.expect("the attachment belongs to Segment in the selected file");
        } else {
            let errors = result.expect_err("an attachment needs its own file and carrier");
            assert!(
                errors
                    .iter()
                    .any(|error| error.message.contains("no domain of that name")),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn a_file_qualified_domain_still_requires_its_declared_carrier() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    for (domains, accepts_byte) in [
        ("domain u16::Tag; domain u8::Tag;", true),
        ("domain u16::Tag;", false),
    ] {
        let (mut files, root) = captured(
            package,
            "machine value() -> u8 in |units|::Tag { 7u8 as + |units|::Tag }",
        );
        let units = capture_file(&mut files, "product", package, "units.omg", domains);
        let mut stage = product(files, root, package, &[]).unwrap();
        stage.parsed.roots.push(units);
        stage
            .parsed
            .imports
            .push(SourceScopedTopLevelBinding::file_import(
                root, units, "units",
            ));
        let result = compile(stage, None);
        if accepts_byte {
            result.expect("the selected file declares Tag on the operand type");
        } else {
            let errors = result.expect_err("a domain on u16 cannot qualify a u8");
            assert!(
                errors.iter().any(|error| error.message.contains("Tag")),
                "{errors:?}"
            );
        }
    }
}

/// The same three files met in another order publish the same Psi.
/// `main.omg` uses a record and a machine from each of `a.omg` and
/// `b.omg`. One compilation captures and imports `a` before `b`, the other
/// `b` before `a`; nothing else differs, so the published bytes must not.
///
/// `source-rust/subsystems/compiler/psi/artifact/wire/encoding.md`, "Canonical form": "Unordered sets
/// are strictly sorted by stable identity or canonical bytes".
#[test]
fn the_order_files_are_met_in_does_not_change_the_published_psi() {
    let package = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    let main = "machine main() -> u16 {
            let low: u8 = |a|::alpha(|a|::Alpha { v: 3u8 });
            |b|::beta(|b|::Beta { w: 4u16 })
        }";
    let a = "public data Alpha { v: u8; }
        public machine alpha(x: Alpha) -> u8 { x.v }";
    let b = "public data Beta { w: u16; }
        public machine beta(y: Beta) -> u16 { y.w }";
    let publish = |order: [(&str, &str, &str); 2]| {
        let (mut files, root) = captured(package, main);
        let mut imported = Vec::new();
        for (alias, file, text) in order {
            imported.push((
                alias,
                capture_file(&mut files, "product", package, file, text),
            ));
        }
        let mut stage = product(files, root, package, &[]).unwrap();
        for (alias, source) in imported {
            stage.parsed.roots.push(source);
            stage
                .parsed
                .imports
                .push(SourceScopedTopLevelBinding::file_import(
                    root, source, alias,
                ));
        }
        compile(stage, None).unwrap().to_bytes()
    };
    let forward = publish([("a", "a.omg", a), ("b", "b.omg", b)]);
    let backward = publish([("b", "b.omg", b), ("a", "a.omg", a)]);
    let differing = forward
        .iter()
        .zip(&backward)
        .filter(|(x, y)| x != y)
        .count();
    assert!(
        forward == backward,
        "{differing} of {} bytes differ",
        forward.len()
    );
}

fn proof_product(source: &str) -> StageSource<'static> {
    let package = PackageKeyIdentity::from_digest([0x79; 32]).unwrap();
    let (mut files, root) = captured(package, source);
    let core = Path::new("toolchain/core");
    let foundation = files
        .add_with_metadata(
            std::path::PathBuf::from("toolchain/core/proof/foundation.omg"),
            include_str!("../../../../../source/library/core/proof/foundation.omg").into(),
            core.to_owned(),
            None,
            SourceOrigin::Toolchain,
        )
        .source_id;
    let mut stage = product(files, root, package, &[]).unwrap();
    stage.parsed.roots.push(foundation);
    stage
        .parsed
        .imports
        .push(SourceScopedTopLevelBinding::file_import(
            root, foundation, "proof",
        ));
    stage
}

#[test]
fn unbounded_integer_identity_publishes_and_reopens_with_its_original_values() {
    use semantic_vocabulary::{IntegerSign, IntegerType, Proposition, ScalarTerm};

    for (carrier, sign) in [("i", IntegerSign::Signed), ("u", IntegerSign::Unsigned)] {
        let source = format!("use {{omega}}/language/core/proof/foundation.omg as proof;
            let same(x: {carrier}, y: {carrier}): |proof|::Type<0> = |proof|::Identity::<{carrier}>(x, y);
            public machine forward(x: {carrier}, y: {carrier}) requires x == y ensures same(x, y) {{}}
            public machine backward(x: {carrier}, y: {carrier}) requires same(x, y) ensures x == y {{}}
            machine main() ensures same(340282366920938463463374607431768211456{carrier},
                                         340282366920938463463374607431768211456{carrier}) {{}}");
        let bytes = compile(proof_product(&source), None).unwrap().to_bytes();
        let received = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
        let integer = IntegerType::unbounded(sign);
        let literal =
            ScalarTerm::integer_literal(integer, bignum::BigInt::from_i128(1).shl_bits(128))
                .unwrap();
        assert!(received.semantic_module().machines.iter().any(|machine| {
            machine.ensures.iter().any(|clause| {
                let Proposition::DeclarationIdentity(identity) = &clause.proposition else {
                    return false;
                };
                identity.integer_subjects() == Some((integer, &literal, &literal))
            })
        }));
        assert_eq!(received.to_bytes(), bytes);
    }
}

#[test]
fn identity_checks_the_complete_applied_data_type_of_both_subjects() {
    let check =
        |source: &str| source_compiler::check(proof_product(source), &mut Default::default());
    let source = r#"use {omega}/language/core/proof/foundation.omg as proof;
data Holder<T> { field: T; }
machine carry(left: Holder<Holder<u32>>, right: Holder<Holder<u32>>)
requires |proof|::Identity::<Holder<Holder<u32>>>(left, right)
ensures |proof|::Identity::<Holder<Holder<u32>>>(left, right)
{}
machine main() {}
"#;
    check(source).expect("the same typed equality is available in the entry assumptions");

    let changed = source.replace(
        "Identity::<Holder<Holder<u32>>>",
        "Identity::<Holder<Holder<u16>>>",
    );
    let wrong_type = check(&changed).expect_err("the innermost type differs from both subjects");
    assert!(
        wrong_type.iter().any(|error| error
            .message
            .contains("Identity operand differs from the written carrier")),
        "{wrong_type:?}"
    );

    let unproved = source.replace(
        "requires |proof|::Identity::<Holder<Holder<u32>>>(left, right)\n",
        "",
    );
    let missing = check(&unproved).expect_err("two independent values supply no identity proof");
    assert!(
        missing
            .iter()
            .any(|error| error.message.contains("cannot prove ensures")),
        "{missing:?}"
    );
}

fn core_product(package: PackageKeyIdentity, source: &str) -> StageSource<'static> {
    use std::collections::BTreeMap;

    fn collect_core_files(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                collect_core_files(&path, out);
            } else if path.extension().is_some_and(|ext| ext == "omg")
                && path.file_name().is_some_and(|name| name != "build.omg")
            {
                out.push(path);
            }
        }
    }

    let core_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../source/library/core")
        .canonicalize()
        .unwrap();
    let mut paths = Vec::new();
    collect_core_files(&core_root, &mut paths);
    paths.sort();

    let (mut files, root) = captured(package, source);
    let mut by_rel = BTreeMap::<String, SourceId>::new();
    let mut core_sources = Vec::with_capacity(paths.len());
    for path in paths {
        let rel = path
            .strip_prefix(&core_root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let text = std::fs::read_to_string(&path).unwrap();
        let id = files
            .add_with_metadata(
                path,
                text.clone(),
                core_root.clone(),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        by_rel.insert(rel.clone(), id);
        core_sources.push((rel, id, text));
    }

    let mut stage = product(files, root, package, &[]).unwrap();
    for (_, id, _) in &core_sources {
        stage.parsed.roots.push(*id);
    }

    let mut bind_imports = |from_rel: Option<&str>, from_id: SourceId, text: &str| {
        for line in text.lines() {
            let trimmed = line.trim();
            let Some(rest) = trimmed.strip_prefix("use ") else {
                continue;
            };
            let Some(stmt) = rest.strip_suffix(';') else {
                continue;
            };
            let (raw_path, explicit_alias) = match stmt.split_once(" as ") {
                Some((path, alias)) => (path.trim(), Some(alias.trim())),
                None => (stmt.trim(), None),
            };
            let rel = if let Some(core_rel) = raw_path.strip_prefix("{omega}/language/core/") {
                core_rel.to_owned()
            } else if let Some(owner_rel) = from_rel {
                match owner_rel.rsplit_once('/') {
                    Some((dir, _)) => format!("{dir}/{raw_path}"),
                    None => raw_path.to_owned(),
                }
            } else {
                continue;
            };
            let Some(&target_id) = by_rel.get(&rel) else {
                continue;
            };
            let alias = explicit_alias.unwrap_or_else(|| {
                Path::new(&rel)
                    .file_stem()
                    .and_then(|stem| stem.to_str())
                    .unwrap()
            });
            stage
                .parsed
                .imports
                .push(SourceScopedTopLevelBinding::file_import(
                    from_id, target_id, alias,
                ));
        }
    };
    bind_imports(None, root, source);
    for (rel, id, text) in &core_sources {
        bind_imports(Some(rel), *id, text);
    }
    stage
}

#[test]
fn routed_membership_tests_require_evidence_for_the_completed_operand() {
    let package = PackageKeyIdentity::from_digest([0x76; 32]).unwrap();
    for (declaration, carrier) in [("", "u32"), ("data Word { bits: u32; }", "Word")] {
        let definitions = format!(
            "use {{omega}}/language/core/memory/layout.omg as layout;
             use {{omega}}/language/core/types/reflect.omg as reflect;
             {declaration}
             domain {carrier}::Stamp access |layout|::IssuedBy<|reflect|::callable(issue)>;
             machine issue(x: {carrier}) -> {carrier} ensures result in Stamp {{
                 let held: {carrier} in Stamp = x as +Stamp;
                 held as -Stamp
             }}"
        );
        for (qualifier, body, accepts) in [
            (" in Stamp", "x in Stamp".to_string(), true),
            (
                "",
                format!("let plain: {carrier} = issue(x); plain in Stamp"),
                true,
            ),
            ("", "x in Stamp".to_string(), false),
            (
                "",
                format!("let proved: {carrier} = issue(x); y in Stamp"),
                false,
            ),
            (
                "",
                format!("mutable proved: {carrier} = issue(x); proved = y; proved in Stamp"),
                false,
            ),
        ] {
            let source = format!(
                "{definitions}
                machine test(x: {carrier}{qualifier}, y: {carrier}) -> bool {{ {body} }}"
            );
            let result = compile(core_product(package, &source), None);
            if accepts {
                result.expect("the operand carries authorized provenance");
            } else {
                let errors = result.expect_err("a routed test needs evidence for its own operand");
                assert!(
                    errors
                        .iter()
                        .any(|error| error.message.contains("authorized provenance")),
                    "{errors:?}"
                );
            }
        }
    }
}

#[test]
fn routed_membership_tests_preserve_the_domain_index() {
    let package = PackageKeyIdentity::from_digest([0x77; 32]).unwrap();
    for (declaration, carrier) in [("", "u64"), ("data Word { bits: u64; }", "Word")] {
        for index in [7, 8] {
            let source = format!(
                "use {{omega}}/language/core/memory/layout.omg as layout;
                 use {{omega}}/language/core/types/reflect.omg as reflect;
                 {declaration}
                 domain<const N: u64> {carrier}::Stamp<N> access |layout|::IssuedBy<|reflect|::callable(issue)>;
                 machine issue(x: {carrier}) -> {carrier} in Stamp<8> {{ x as +Stamp<8> }}
                 machine test(x: {carrier} in Stamp<8>) -> bool {{ x in Stamp::<{index}> }}"
            );
            let result = compile(core_product(package, &source), None);
            if index == 8 {
                result.expect("the qualified formal and the test use the same application");
            } else {
                let errors = result.expect_err("the other index needs its own issuance");
                assert!(
                    errors
                        .iter()
                        .any(|error| error.message.contains("authorized provenance")),
                    "{errors:?}"
                );
            }
        }
    }
}

#[test]
fn removing_a_domain_from_an_owned_argument_preserves_its_callers_other_field() {
    let package = PackageKeyIdentity::from_digest([0x65; 32]).unwrap();
    let source = "use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
data Cell [linear] { n: u64; }
domain Cell::Granted access |layout|::IssuedBy<|reflect|::callable(issue)>;
domain Cell::Vacant access |layout|::IssuedBy<|reflect|::callable(issue)>;
data Vacant = Cell in Cell::Granted & Cell::Vacant;
data Pair [linear] { taken: Vacant; rest: Vacant; }
data Wrapped [linear] { used: Cell in Cell::Granted; }
data Output [linear] { used: Wrapped; rest: Vacant; }
machine issue(v: Cell) -> Vacant { v as +Cell::Granted +Cell::Vacant }
machine take(v: Vacant) -> Wrapped { Wrapped { used: v as =Cell::Granted -Cell::Vacant } }
machine carry(pair: Pair) -> Output { Output { used: take(pair.taken), rest: pair.rest } }
machine main() {}";
    let artifact = source_compiler::inspect(core_product(package, source), "carry")
        .expect("the caller retains the unpassed field and both of its domains");
    let bytes = artifact.to_bytes();
    let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("replay preserves the independent grant when take consumes its argument");
    assert_eq!(reopened.to_bytes(), bytes);

    let missing_grant = source.replace(
        "taken: Vacant; rest: Vacant;",
        "taken: Vacant; rest: Cell in Cell::Vacant;",
    );
    let errors = source_compiler::inspect(core_product(package, &missing_grant), "carry")
        .expect_err("the caller must supply the grant on the second field itself");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("Cell::Granted")),
        "{errors:?}"
    );
}

#[test]
fn a_generic_array_store_retains_the_replacement_loan() {
    let package = PackageKeyIdentity::from_digest([0x78; 32]).unwrap();
    let source = r#"
        public data Cell { value: u64; }
        data Reader<'a> [copy] { cell: @'a Cell; }
        machine put<T [copy]>(slots: @mutable [T; 2], index: u64, next: @T)
        requires index < 2 { slots[index] = $next; }
        public machine read<'a>(first: @'a mutable Cell, second: @'a mutable Cell) -> u64 {
            let old: Reader<'a> = Reader { cell: @$first };
            let new: Reader<'a> = Reader { cell: @$second };
            mutable slots: [Reader<'a>; 2] = [old, old];
            put::<Reader<'a>>(@mutable slots, 1u64, @new);
            slots[1].cell.value
        }"#;
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    let conflict = source.replace(
        "slots[1].cell.value",
        "second.value = 6u64; slots[1].cell.value",
    );
    let (files, root) = captured(package, &conflict);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("conflicting loans")),
        "{errors:?}"
    );
}

#[test]
fn a_bounded_addend_extends_a_scaled_count() {
    let package = PackageKeyIdentity::from_digest([0x78; 32]).unwrap();
    let source = r#"
        machine accept(count: u64, total: u64) -> u64
        requires count <= 12
        requires total <= count * 1000000
        { total }
        public machine extend(count: u64, total: u64, next: u64) -> u64
        requires count < 12
        requires total <= count * 1000000
        requires next <= 1000000
        { accept(count + 1, total + next) }"#;
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None).unwrap();

    let oversized = source.replace("next <= 1000000", "next <= 1000001");
    let (files, root) = captured(package, &oversized);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("cannot prove requires contract for call accept")),
        "{errors:?}"
    );
}

#[test]
fn issued_by_supports_boundary_crossing_direct_conformer_and_lifetime_callable_issuers() {
    let package = PackageKeyIdentity::from_digest([0x79; 32]).unwrap();

    // 1. Boundary provider crossing under IssuedByAny (positive + negative twins).
    let boundary_source = r#"
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
public data Folder {}
public domain Folder::Writable
access |layout|::IssuedByAny<2, [|reflect|::callable(Desktop::choose_folder), |reflect|::callable(fallback_issuer)]>;
public boundary trait Desktop {
    machine choose_folder() -> Folder
    ensures result in Folder::Writable
    reaches Desktop;
}
machine fallback_issuer() -> Folder {
    Folder {}
}
machine provider_choose() -> Folder
satisfies Desktop::choose_folder
ensures result in Folder::Writable {
    Folder {}
}
machine main() {}
"#;
    compile(core_product(package, boundary_source), None)
        .expect("boundary provider crossing should establish IssuedByAny boundary route");
    let unrouted_boundary = boundary_source.replace(
        "IssuedByAny<2, [|reflect|::callable(Desktop::choose_folder), |reflect|::callable(fallback_issuer)]>",
        "IssuedBy<|reflect|::callable(fallback_issuer)>",
    );
    let errors = compile(core_product(package, &unrouted_boundary), None)
        .expect_err("boundary provider without boundary route must not establish on crossing");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("normal completion")),
        "{errors:?}"
    );
    let conformer_callable = boundary_source.replace(
        "|reflect|::callable(fallback_issuer)",
        "|reflect|::callable(provider_choose)",
    );
    let errors = compile(core_product(package, &conformer_callable), None)
        .expect_err("declared conformer cannot be selected directly in reflect::callable");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("cannot select a declared conformer")),
        "{errors:?}"
    );

    // 2. Direct machine conformer (`satisfies Trait::req`) under IssuedBy (positive + negative twin).
    let conformer_source = r#"
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
data Token { value: u64; }
domain Token::Issued
access |layout|::IssuedBy<|reflect|::callable(TokenIssuer::issue)>;
trait TokenIssuer {
    machine issue(value: u64) -> Token in Issued
    ensures result in Token::Issued;
}
machine issue(value: u64) -> Token in Issued
satisfies TokenIssuer::issue
ensures result in Token::Issued {
    Token { value: value } as +Issued
}
machine main() -> u64 {
    let token: Token in Issued = issue(41);
    token.value
}
"#;
    compile(core_product(package, conformer_source), None)
        .expect("standalone satisfies conformer should authorize CheckedRequirement issuance");
    let non_conformer = conformer_source.replace("satisfies TokenIssuer::issue\n", "");
    let errors = compile(core_product(package, &non_conformer), None)
        .expect_err("non-conformer machine must be refused on CheckedRequirement issuance");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("establishment routes")),
        "{errors:?}"
    );

    // 3. Bare lifetime-parameterized callable in IssuedBy (positive + negative twin).
    let lifetime_source = r#"
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
data Handle { value: u64; }
data HandleView<'owner> { value: @'owner u64; }
domain HandleView::OpenView
access |layout|::IssuedBy<|reflect|::callable(borrow_handle)>;
machine borrow_handle<'owner>(handle: @'owner Handle) -> HandleView<'owner> in OpenView {
    HandleView { value: @handle.value } as +OpenView
}
machine observe(view: HandleView in OpenView) -> u64 { $view.value }
machine main() -> u64 {
    let handle: Handle = Handle { value: 41 };
    observe(borrow_handle(@handle))
}
"#;
    compile(core_product(package, lifetime_source), None)
        .expect("bare lifetime-parameterized callable should authorize IssuedBy");
    let forged_view = lifetime_source.replace(
        "observe(borrow_handle(@handle))",
        "let forged: HandleView in OpenView = HandleView { value: @handle.value } as +OpenView; observe(forged)",
    );
    let errors = compile(core_product(package, &forged_view), None)
        .expect_err("non-issuer forging a lifetime-parameterized IssuedBy domain must fail");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("establishment routes")),
        "{errors:?}"
    );
}

#[test]
fn migrated_issued_by_probes_compile_cleanly() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(4)
        .expect("workspace root");
    for (index, probe) in [
        "samples/spec/language/established_by_domains/main.omg",
        "samples/spec/language/domain_erasure_established/main.omg",
        "samples/spec/language/domain_grant_erasure/main.omg",
    ]
    .into_iter()
    .enumerate()
    {
        let package = PackageKeyIdentity::from_digest([0x80 + index as u8; 32]).unwrap();
        let source = std::fs::read_to_string(root.join(probe))
            .unwrap_or_else(|error| panic!("read {probe}: {error}"));
        compile(core_product(package, &source), None)
            .unwrap_or_else(|errors| panic!("probe {probe} failed: {errors:?}"));
    }
    for (index, probe) in [
        "samples/spec/resources/borrowed_handle/main.omg",
        "samples/spec/resources/borrowed_stream_window/main.omg",
    ]
    .into_iter()
    .enumerate()
    {
        let package = PackageKeyIdentity::from_digest([0x90 + index as u8; 32]).unwrap();
        let source = std::fs::read_to_string(root.join(probe))
            .unwrap_or_else(|error| panic!("read {probe}: {error}"));
        if let Err(errors) = compile(core_product(package, &source), None) {
            assert!(
                !errors.iter().any(|error| {
                    error.message.contains("access policy")
                        || error.message.contains("callable description")
                        || error.message.contains("authorized issuer")
                        || error.message.contains("access caller")
                }),
                "probe {probe} still hit an issuance/access-policy error: {errors:?}"
            );
        }
    }
}

#[test]
fn core_for_each_publishes_selected_application_service_and_enforces_closed_ceilings() {
    let package = PackageKeyIdentity::from_digest([0x7c; 32]).unwrap();
    let source = concat!(
        include_str!("../../../../../source/library/core/collections/iteration.omg"),
        r#"
        data Cell { value: u32; }
        boundary trait MotorControl { machine set_speed(speed: u32) reaches MotorControl; }
        boundary trait Console { machine log(value: u32) reaches Console; }
        machine drive(item: @mutable Cell) satisfies ElementStep<Cell>::apply {
            MotorControl::set_speed(item.value);
        }
        machine print_item(item: @mutable Cell) satisfies ElementStep<Cell>::apply {
            Console::log(item.value);
        }
        machine zero_item(item: @mutable Cell) satisfies ElementStep<Cell>::apply {
            item.value = 0u32;
        }
        public machine run_motor() reaches MotorControl {
            mutable speeds: [Cell; 2] = [Cell { value: 10u32 }, Cell { value: 20u32 }];
            for_each::<Cell, drive>(@mutable speeds[..]);
        }
        public machine run_console() reaches Console {
            mutable items: [Cell; 2] = [Cell { value: 1u32 }, Cell { value: 2u32 }];
            for_each::<Cell, print_item>(@mutable items[..]);
        }
        public machine run_pure() reaches none {
            mutable items: [Cell; 2] = [Cell { value: 1u32 }, Cell { value: 2u32 }];
            for_each::<Cell, zero_item>(@mutable items[..]);
        }"#,
    );
    let (files, root) = captured(package, source);
    let artifact = compile(product(files, root, package, &[]).unwrap(), None)
        .expect("for_each must accept MotorControl, Console, and service-free selections");
    let bytes = artifact.to_bytes();
    assert_eq!(
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
            .unwrap()
            .to_bytes(),
        bytes,
    );

    // Negative twin 1: MotorControl selection under `reaches none` rejects.
    let under_none = source.replace(
        "public machine run_motor() reaches MotorControl",
        "public machine run_motor() reaches none",
    );
    let (files, root) = captured(package, &under_none);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("MotorControl")),
        "MotorControl selection under `reaches none` must reject: {errors:?}"
    );

    // Negative twin 2: MotorControl selection under incompatible `reaches Console` rejects.
    let under_console = source.replace(
        "public machine run_motor() reaches MotorControl",
        "public machine run_motor() reaches Console",
    );
    let (files, root) = captured(package, &under_console);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("MotorControl")),
        "MotorControl selection under `reaches Console` must reject: {errors:?}"
    );
}

#[test]
fn conformance_evidence_members_retain_distinct_deferred_reach_across_forwarding() {
    let package = PackageKeyIdentity::from_digest([0x7d; 32]).unwrap();
    let source = r#"
        boundary trait MotorControl { machine set_speed(speed: u32) reaches MotorControl; }
        boundary trait Console { machine log(value: u32) reaches Console; }
        trait Dual<T> {
            machine first(x: T);
            machine second(x: T);
        }
        MotorAndPure satisfies Dual<u32> {
            machine first(x: u32) { MotorControl::set_speed(x); }
            machine second(x: u32) {}
        }
        machine call_first<T, const S: Dual<T>>(x: T) { S::first(x); }
        machine call_second<T, const S: Dual<T>>(x: T) { S::second(x); }
        machine wrap_second<T, const S: Dual<T>>(x: T) { call_second::<T, S>(x); }
        public machine pure_caller() reaches none {
            call_second::<u32, MotorAndPure>(1u32);
            wrap_second::<u32, MotorAndPure>(2u32);
        }
        public machine motor_caller() reaches MotorControl {
            call_first::<u32, MotorAndPure>(3u32);
        }"#;
    let (files, root) = captured(package, source);
    compile(product(files, root, package, &[]).unwrap(), None)
        .expect("two members of one conformance evidence binder must retain distinct reach rows across forwarding");

    // Negative twin 1: calling the MotorControl member under `reaches none` rejects.
    let effectful_under_none = source.replace(
        "public machine motor_caller() reaches MotorControl",
        "public machine motor_caller() reaches none",
    );
    let (files, root) = captured(package, &effectful_under_none);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("MotorControl")),
        "calling MotorControl member under `reaches none` must reject: {errors:?}"
    );

    // Negative twin 2: unresolved open member projection under a finite generic ceiling rejects.
    let finite_generic = source.replace(
        "machine call_first<T, const S: Dual<T>>(x: T) {",
        "machine call_first<T, const S: Dual<T>>(x: T) reaches none {",
    );
    let (files, root) = captured(package, &finite_generic);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("open abstract service reach")),
        "open evidence member under finite generic ceiling must reject: {errors:?}"
    );

    // Negative twin 3: forwarding an open evidence member under a finite generic ceiling rejects.
    let finite_wrapper = source.replace(
        "machine wrap_second<T, const S: Dual<T>>(x: T) {",
        "machine wrap_second<T, const S: Dual<T>>(x: T) reaches none {",
    );
    let (files, root) = captured(package, &finite_wrapper);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("open abstract service reach")),
        "forwarded open evidence member under finite generic ceiling must reject: {errors:?}"
    );

    // Negative twin 4: omitting `reaches` on a boundary requirement rejects.
    let open_boundary = source.replace(
        "machine set_speed(speed: u32) reaches MotorControl;",
        "machine set_speed(speed: u32);",
    );
    let (files, root) = captured(package, &open_boundary);
    let Err(errors) = product(files, root, package, &[]) else {
        panic!("boundary requirement with omitted `reaches` must reject");
    };
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("must declare an explicit `reaches` clause")),
        "boundary requirement with omitted `reaches` must reject: {errors:?}"
    );
}

#[test]
fn mismatched_domain_owner_in_generic_size_of_diagnoses_before_lowering() {
    let package = PackageKeyIdentity::from_digest([0x7a; 32]).unwrap();
    let positive = "
        data Workspace { count: u64; }
        domain Workspace::Storage;
        data Run<P, T> { value: T; }

        machine probe() -> u64 {
            size_of::<Run<Workspace in Workspace::Storage, Workspace>>()
        }
    ";
    let (files, root) = captured(package, positive);
    compile(product(files, root, package, &[]).unwrap(), None)
        .expect("matching domain owner inside generic size_of must compile");

    // Negative twin 1: undeclared domain owner used in generic size_of must reject in Stage 03.
    let undeclared_owner = "
        data Workspace { count: u64; }
        domain Other::Storage;
        data Run<P, T> { value: T; }

        machine probe() -> u64 {
            size_of::<Run<Workspace in Other::Storage, Workspace>>()
        }
    ";
    let (files, root) = captured(package, undeclared_owner);
    let errors = compile(product(files, root, package, &[]).unwrap(), None)
        .expect_err("mismatched undeclared domain owner inside generic size_of must reject");
    assert!(
        errors.iter().any(|error| {
            error.stage == Some(diagnostics::DiagnosticStage::Typing)
                && error.message.contains("does not apply to type")
                && error.message.contains("owner type `Other` is not declared")
                && error.source_span.is_some()
        }),
        "expected Stage 03 carrier-mismatch diagnostic with source span, got: {errors:?}"
    );

    // Negative twin 2: declared wrong domain owner used in generic size_of must reject in Stage 03.
    let declared_other_owner = "
        data Workspace { count: u64; }
        data Other { count: u64; }
        domain Other::Storage;
        data Run<P, T> { value: T; }

        machine probe() -> u64 {
            size_of::<Run<Workspace in Other::Storage, Workspace>>()
        }
    ";
    let (files, root) = captured(package, declared_other_owner);
    let errors = compile(product(files, root, package, &[]).unwrap(), None)
        .expect_err("mismatched declared domain owner inside generic size_of must reject");
    assert!(
        errors.iter().any(|error| {
            error.stage == Some(diagnostics::DiagnosticStage::Typing)
                && error.message.contains("does not apply to type")
                && error.source_span.is_some()
        }),
        "expected Stage 03 carrier-mismatch diagnostic with source span, got: {errors:?}"
    );

    // Negative twin 3: unused domain with an undeclared owner type rejects cleanly (no ICE).
    let unused_undeclared_owner = "
        data Workspace { count: u64; }
        domain Workspace::Storage;
        domain Other::Storage;
        data Run<P, T> { value: T; }

        machine probe() -> u64 {
            size_of::<Run<Workspace in Workspace::Storage, Workspace>>()
        }
    ";
    let (files, root) = captured(package, unused_undeclared_owner);
    let errors = compile(product(files, root, package, &[]).unwrap(), None)
        .expect_err("domain with undeclared owner type must reject");
    assert!(
        errors
            .iter()
            .all(|error| !error.message.contains("internal compiler error")),
        "unused domain with undeclared owner must not ICE, got: {errors:?}"
    );
}
