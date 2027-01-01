// Integration tests exercising the public `StageSource` compilation boundary (`compile`
// and `check`) across postconditions, borrow lifetimes, static callbacks, generic/nested
// machines, and direct-dependency scoping.
use declaration_scope::ProductDeclarationScope;
use semantic_vocabulary::{PackageKeyIdentity, source_selections::ProductTarget};
use source_admission::{SourceOrigin, SourceResolutionStratum};
use source_compiler::compile_product::ProductSourceInputs;
use source_compiler::representations::declaration_selection::ProductEntryBinding;
use source_compiler::representations::source_inputs::SourceMap;
use source_compiler::representations::source_symbols::SourceScopedTopLevelBinding;
use source_compiler::{StageSource, compile};
use source_provenance::DependencyScope;
use source_text::SourceId;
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

#[allow(dead_code)]
fn product_raw<'a>(
    files: SourceMap,
    root: SourceId,
    package: PackageKeyIdentity,
    selections: &'a [ProductEntryBinding],
) -> Result<StageSource<'a>, Vec<diagnostics::Diagnostic>> {
    Ok(StageSource {
        parsed: std::sync::Arc::new(source_compiler::ParsedStageSources::parse(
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
        parsed: std::sync::Arc::new(source_compiler::ParsedStageSources::parse(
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
        let parsed = Arc::make_mut(&mut stage.parsed);
        parsed.roots.push(policy);
        parsed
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
fn indexed_record_store_allows_tail_reborrow_after_the_last_use() {
    let package = PackageKeyIdentity::from_digest([0x54; 32]).unwrap();
    let source = r#"
        public data Row [copy] { valid: bool8; kind: u32; }
        public machine fill(rows: @mutable [Row], value: Row)
        terminates by rows.length {
            transition rows.length > 0 {
                true -> fill_advance(rows, move value),
                false -> {}
            }

            machine fill_advance(rows: @mutable [Row], value: Row)
        terminates by rows.length
                requires rows.length > 0 {
                    rows[0] = value;
                    fill(@mutable rows[1..], value)
                }
        }"#;
    let (files, root) = captured(package, source);
    let artifact = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    let bytes = artifact.to_bytes();
    let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(reopened.to_bytes(), bytes);
}

#[test]
fn indexed_record_update_checks_all_tail_transfers() {
    let package = PackageKeyIdentity::from_digest([0x59; 32]).unwrap();
    // Every back edge transfers a copy of a row read through the same view.
    // Following each combination of prior writes makes even this small graph
    // prohibitively expensive to check. Each nested machine has to declare
    // the facts it needs, including those established by the dispatch guard.
    let source = r#"
        public data Row [copy] { visited: bool8; mark: u32; }
        public machine visit(rows: @mutable [Row], index: u64, fuel: u64)
        terminates by fuel {
            transition {
                index >= rows.length || fuel == 0 -> {},
                _ -> visit_advance(rows, index, fuel)
            }

            machine visit_advance(rows: @mutable [Row], index: u64, fuel: u64)
            terminates by fuel
            requires index < rows.length
            requires fuel > 0 {
                mutable row: Row = rows[index];
                row.visited = true;
                transition {
                    index == 0 -> visit_step_2(rows, index, fuel, move row),
                    index == 1 -> visit_step_3(rows, index, fuel, move row),
                    index == 2 -> visit_step_4(rows, index, fuel, move row),
                    _ -> visit_step_5(rows, index, fuel, move row)
                }

                machine visit_step_2(rows: @mutable [Row], index: u64, fuel: u64, initial_row: Row)
                terminates by fuel
                requires index < rows.length
                requires fuel > 0
                requires index == 0 {
                    mutable row: Row = move initial_row;
                    row.mark = 1;
                    rows[index] = row;
                    visit(rows, 1, fuel - 1)
                }

                machine visit_step_3(rows: @mutable [Row], index: u64, fuel: u64, initial_row: Row)
                terminates by fuel
                requires index < rows.length
                requires fuel > 0
                requires index == 1 {
                    mutable row: Row = move initial_row;
                    row.mark = 2;
                    rows[index] = row;
                    visit(rows, 2, fuel - 1)
                }

                machine visit_step_4(rows: @mutable [Row], index: u64, fuel: u64, initial_row: Row)
                terminates by fuel
                requires index < rows.length
                requires fuel > 0
                requires index == 2 {
                    mutable row: Row = move initial_row;
                    row.mark = 3;
                    rows[index] = row;
                    visit(rows, 3, fuel - 1)
                }

                machine visit_step_5(rows: @mutable [Row], index: u64, fuel: u64, row: Row)
                terminates by fuel
                requires index < rows.length
                requires fuel > 0
                requires index != 0
                requires index != 1
                requires index != 2 {
                    rows[index] = row;
                    visit(rows, 0, fuel - 1)
                }
            }
        }"#;
    let (files, root) = captured(package, source);
    let artifact = compile(product(files, root, package, &[]).unwrap(), None).unwrap();
    let bytes = artifact.to_bytes();
    let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(reopened.to_bytes(), bytes);

    // Leave the public guard intact. Without the written contracts the
    // same transfers must fail at the index and subtraction obligations.
    let unguarded = source
        .replace("requires index < rows.length", "")
        .replace("requires fuel > 0", "");
    let (files, root) = captured(package, &unguarded);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    for reason in ["storage index bounds", "may overflow"] {
        assert!(
            errors.iter().any(|error| error.message.contains(reason)),
            "{errors:?}"
        );
    }
}

#[test]
fn indexed_record_store_cannot_keep_a_competing_mutable_view() {
    let package = PackageKeyIdentity::from_digest([0x55; 32]).unwrap();
    let source = r#"
        public data Row [copy] { kind: u32; }
        public machine walk(rows: @mutable [Row], prior: @mutable [Row]) terminates? {
            transition rows.length > 0 && prior.length > 0 {
                true -> walk_advance(rows, prior),
                false -> {}
            }

            machine walk_advance(rows: @mutable [Row], prior: @mutable [Row]) terminates?
                requires rows.length > 0 && prior.length > 0 {
                    let next: @mutable [Row] = @mutable rows[..];
                    prior[0] = Row { kind: 1 };
                    walk(rows, next)
                }
        }"#;
    let (files, root) = captured(package, source);
    let errors = compile(product(files, root, package, &[]).unwrap(), None).unwrap_err();
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("reference formation overlaps another activation")),
        "{errors:?}"
    );
}

#[test]
fn indexed_record_store_keeps_the_stored_reference_live() {
    let package = PackageKeyIdentity::from_digest([0x56; 32]).unwrap();
    let source = r#"
        data Row<'a> { bytes: @'a [u8]; }
        machine store<'a>(rows: @mutable [Row<'a>], bytes: @'a [u8])
        requires rows.length > 0 {
            rows[0] = Row { bytes: bytes };
        }
        public machine main() {
            mutable src: [u8; 2] = [2, 4];
            let original: [u8; 1] = [0];
            mutable rows: [Row; 1] = [Row { bytes: @original[..] }];
            store(@mutable rows[..], @src[..]);
            {write}
            let borrowed: @[u8] = rows[0].bytes;
            let length: u64 = borrowed.length;
        }"#;
    let check = |write| {
        let (files, root) = captured(package, &source.replace("{write}", write));
        compile(product(files, root, package, &[]).unwrap(), None)
    };
    check("").unwrap();
    let errors = check("src[0] = 3;").unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("conflicting reference remains live")),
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
        let module = artifact.semantic_module();
        assert!(module.entry.is_none());
        assert!(module.interfaces.root_service_reach.concrete.is_empty());
        assert!(
            module
                .interfaces
                .root_service_reach
                .installation_dependencies
                .is_empty()
        );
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
    let source = r#"
        public trait ElementStep<Element> {
            machine apply(element: @mutable Element);
        }

        public machine for_each<Element, const Step: ElementStep<Element>::apply>(
            items: @mutable [Element]
        )
            terminates by items -> Slice::Length
        {
            transition items.length > 0 {
                true -> head(items),
                _ -> done()
            }

            machine head(items: @mutable [Element])
                requires items.length > 0
            {
                Step(@mutable items[0]);
                for_each::<Element, Step>(@mutable items[1..])
            }

            machine done() {}
        }

        data Cell requires value >= 0 { value: i32; }
        machine clear(item: @mutable Cell) satisfies ElementStep<Cell>::apply { item.value = 0; }
        machine main() {
            mutable items: [Cell; 2] = [Cell { value: 1 }, Cell { value: 2 }];
            for_each::<Cell, clear>(@mutable items[..]);
        }"#;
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
fn mutating_call_on_sibling_view_field_preserves_disjoint_field_borrows_and_rejects_same_field_conflict()
 {
    let package = PackageKeyIdentity::from_digest([0x7d; 32]).unwrap();
    let source = r#"
        data Library<'storage> {
            exports: @'storage mutable [u64];
            slots: @'storage mutable [u64];
        }
        machine writer(exports: @[u64], slots: @mutable [u64]) -> u64 {
            match slots.length > 0 {
                true -> { slots[0] = 9u64; },
                false -> {}
            };
            exports.length +| slots.length
        }
        machine read_slice(values: @[u64]) -> u64 {
            values.length
        }
        machine emit(library: @mutable Library) -> u64 {
            {body}
        }
        machine main() {
            mutable ex: [u64; 2] = [1u64, 2u64];
            mutable sl: [u64; 2] = [5u64, 6u64];
            mutable lib: Library = Library {
                exports: @mutable ex[..],
                slots: @mutable sl[..]
            };
            _ = emit(@mutable lib);
        }
    "#;
    let compile_body = |body| {
        let (files, root) = captured(package, &source.replace("{body}", body));
        compile(product(files, root, package, &[]).unwrap(), None)
    };
    // Positive twin: subslice borrow of `library.exports` alongside a mutating call on sibling `library.slots`.
    compile_body("writer(@library.exports[..], library.slots)").expect(
        "disjoint mutable slice fields of a @mutable record may be borrowed simultaneously",
    );
    // Negative twin 1: same field passed both as shared subslice and as mutable argument to a writing call.
    let same_call_errors = compile_body("writer(@library.slots[..], library.slots)").unwrap_err();
    assert!(
        same_call_errors
            .iter()
            .any(|error| error.message.contains("conflicting")),
        "{same_call_errors:?}",
    );
    // Negative twin 2: retained shared subslice of `library.slots` kept live across a mutating call on `library.slots`.
    let retained_errors = compile_body(
        "let aliased: @[u64] = @library.slots[..]; let n: u64 = writer(@library.exports[..], library.slots); n +| read_slice(aliased)",
    )
    .unwrap_err();
    assert!(
        retained_errors
            .iter()
            .any(|error| error.message.contains("conflicting reference remains live")),
        "{retained_errors:?}",
    );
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
            match enter(@mutable ram) == 42 { true -> {}, false -> { crash Trap; } };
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
            match enter(@mutable ram) == 42 { true -> {}, false -> { crash Trap; } };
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
            match enter(@mutable ram) == 42 { true -> {}, false -> { crash Trap; } };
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
            errors.iter().any(|diagnostic| diagnostic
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
        errors.iter().any(|diagnostic| diagnostic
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
        errors
            .iter()
            .any(|diagnostic| diagnostic.message.contains("Trap")),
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
    let parsed = Arc::make_mut(&mut stage.parsed);
    parsed.roots.extend([api, token]);
    parsed.imports.extend([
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
