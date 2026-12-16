//! The standard library's calling vocabulary and a hosted target's calling
//! policy, read from their own source files. A calling policy is compile-time
//! code: the compiler runs its `plan` machine over a boundary's signature to
//! get the placement of each argument, so the checker has to judge that
//! machine and everything it calls before any program can be entered.

use crate::tests::boundary_calls::typed;
use crate::tests::*;

const VOCABULARY: &str =
    include_str!("../../../../../../../../../../../source/library/system/calling.omg");
const SHAPES: &str =
    include_str!("../../../../../../../../../../../source/library/system/entry_shapes.omg");
/// Each hosted target's named policy and its private static plan helper.
const TARGETS: [(&str, &str, &str); 4] = [
    (
        "WindowsX86_64",
        "windows_x86_64_entry_plan",
        include_str!(
            "../../../../../../../../../../../source/library/system/targets/windows_x86_64/entry.omg"
        ),
    ),
    (
        "LinuxX86_64",
        "linux_x86_64_entry_plan",
        include_str!(
            "../../../../../../../../../../../source/library/system/targets/linux_x86_64/entry.omg"
        ),
    ),
    (
        "LinuxArm64",
        "linux_arm64_entry_plan",
        include_str!(
            "../../../../../../../../../../../source/library/system/targets/linux_arm64/entry.omg"
        ),
    ),
    (
        "MacosArm64",
        "macos_arm64_entry_plan",
        include_str!(
            "../../../../../../../../../../../source/library/system/targets/macos_arm64/entry.omg"
        ),
    ),
];

/// Judge the actual source roots as the normal compile-time invocation does.
/// Keep the full verdict so rejection controls can pin its real obligation.
pub(in crate::tests) fn prepared(
    typed: crate::source_state::TypedTrees,
    roots: &[&str],
    publication: terminal_codec::TerminalPublication,
) -> terminal_check_tables::compilation::TerminalCompilation {
    let entries: Vec<_> = typed
        .machines()
        .iter()
        .filter(|machine| {
            let path = typed.symbols.display_path(machine.symbol, "::");
            roots.iter().any(|root| path.ends_with(root))
        })
        .map(|machine| machine.symbol)
        .collect();
    assert!(!entries.is_empty());
    let frozen = crate::prepare_fixture(typed);
    crate::lowering::prepare_compilation(
        &frozen,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        publication,
    )
    .expect("fixture must lower to checker input")
    .program
}

fn judged(text: &str, roots: &[&str]) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    crate::judge_compilation(prepared(
        typed(text),
        roots,
        terminal_codec::TerminalPublication::Invocation,
    ))
}

fn verdict(text: &str, roots: &[&str]) -> String {
    describe_verdicts(judged(text, roots))
}

fn describe_verdicts(verdicts: Vec<Result<RouteVerdict, crate::CompilationRefusal>>) -> String {
    let parts: Vec<String> = verdicts
        .into_iter()
        .map(|verdict| match verdict {
            Err(crate::CompilationRefusal::Elaboration(refusal))
            | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
            Ok(RouteVerdict::Accepted(accepted)) => match accepted.publish_invocation() {
                Ok(_) => "accepted".to_owned(),
                Err(error) => format!("accepted and not published: {error:?}"),
            },
            Ok(RouteVerdict::Rejected { unproved, .. }) if !unproved.is_empty() => unproved
                .iter()
                .map(|entry| format!("{}: {}", entry.statement, entry.detail))
                .collect::<Vec<_>>()
                .join(" | "),
            other => format!("{other:?}"),
        })
        .collect();
    parts.join("; ")
}

fn typed_hosted_policy(policy: &str) -> crate::source_state::TypedTrees {
    use crate::frontend_fixture::{Lexer, parse};
    use crate::source_symbols::SourceScopedTopLevelBinding;
    use std::sync::Arc;

    let mut sources = crate::source_inputs::SourceMap::default();
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xbc; 32]).unwrap();
    let mut syntax = syntax_trees::SyntaxTrees::default();
    let mut add_file = |root: &std::path::Path, name: &str, text: &str, owner, origin| {
        let id = sources
            .add_checked_instance(
                root.join(name),
                text,
                root.into(),
                owner,
                origin,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = Lexer::new(text).tokenize().unwrap();
        parse(&mut syntax, id, &tokens).unwrap();
        id
    };
    let library = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../../source/library");
    let observations = add_file(
        &library.join("core"),
        "collections/byte_observation.omg",
        include_str!(
            "../../../../../../../../../../../source/library/core/collections/byte_observation.omg"
        ),
        None,
        source_admission::SourceOrigin::Toolchain,
    );
    let _indexing = add_file(
        &library.join("core"),
        "collections/indexing.omg",
        include_str!(
            "../../../../../../../../../../../source/library/core/collections/indexing.omg"
        ),
        None,
        source_admission::SourceOrigin::Toolchain,
    );
    let mut add_system = |name, text| {
        add_file(
            std::path::Path::new("system"),
            name,
            text,
            Some(package),
            source_admission::SourceOrigin::User,
        )
    };
    let abi = add_system("calling.omg", VOCABULARY);
    let shapes = add_system("entry_shapes.omg", SHAPES);
    let entry = add_system("entry.omg", policy);
    let resolved =
        crate::resolution::test_support::resolve_complete(crate::resolution::ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources)),
            top_level_bindings: vec![
                SourceScopedTopLevelBinding::file_import(abi, observations, "bytes"),
                SourceScopedTopLevelBinding::file_import(shapes, abi, "abi"),
                SourceScopedTopLevelBinding::file_import(entry, abi, "abi"),
                SourceScopedTopLevelBinding::file_import(entry, shapes, "shapes"),
            ],
            retained_base: None,
        })
        .unwrap();
    crate::typing::lower_symbol_resolved_trees(&resolved).unwrap()
}

/// Each hosted target's policy as the library declares it, less the lines
/// that tie it to the core package's entry trait: from the named policy to
/// its `...Application` boundary trait. The entry closure is accepted and
/// published as an invocation, which is how the compiler will run it; the
/// second part is the witness that the static plan helper gives
/// `CallingPolicy::plan`, which is judged and is no invocation.
#[test]
fn each_hosted_calling_policy_is_judged() {
    let mut verdicts = Vec::new();
    for (policy, plan, source) in TARGETS {
        let start = source
            .find(&format!(
                "{policy}CallingPolicy satisfies |abi|::CallingPolicy"
            ))
            .unwrap();
        let end = source[start..]
            .find(
                "
boundary trait ",
            )
            .unwrap()
            + start;
        let typed = typed_hosted_policy(&source[start..end]);
        let program = prepared(
            typed,
            &[plan],
            terminal_codec::TerminalPublication::Invocation,
        );
        verdicts.push((policy, describe_verdicts(crate::judge_compilation(program))));
    }
    for (policy, verdict) in &verdicts {
        let (closure, witness) = verdict.split_once("; ").unwrap_or((verdict, ""));
        assert_eq!(closure, "accepted", "{policy}: {verdicts:#?}");
        assert!(
            witness.starts_with("accepted and not published"),
            "{policy}: {witness}"
        );
    }
}

/// Two table cells read at `first` and `second` under `guard`.
fn guarded_index(guard: &str) -> String {
    verdict(
        &format!(
            r#"
data Table [copy] {{ cells: [u32; 256]; count: u64; }}
machine pick(table: Table, first: u64, second: u64) -> u32 {{
    transition {guard} {{
        true -> sum(table.cells[first], table.cells[second]),
        _ -> none()
    }}
    machine sum(left: u32, right: u32) -> u32 {{ left }}
    machine none() -> u32 {{ 0 }}
}}
"#
        ),
        &["pick"],
    )
}

const UNSAFE_INDEX: &str = "cannot prove operation safety in machine `pick`";

/// `a && b && c` is two joins: the first's result is the second's left
/// operand. On the edge where that operand is true the first join's
/// predicate has one alternative left, and the second join states it, so
/// the arm a guard of any width selects knows every conjunct. The policy's
/// `semantic_indices` indexes under four.
#[test]
fn an_arm_knows_every_conjunct_of_its_guard() {
    for guard in [
        "first < 256 && second < 256",
        "first < 256 && second < 256 && first < table.count",
        "first < 256 && second < 256 && first < table.count && second < table.count",
        "first < table.count && second < table.count && first < 256 && second < 256",
    ] {
        assert_eq!(guarded_index(guard), "accepted", "{guard}");
    }
    // The failing twins differ in the guard only: one index is left
    // unbounded, one bound is too wide, one conjunct is only an alternative.
    for guard in [
        "first < 256 && first < table.count",
        "first < 300 && second < 256 && first < table.count",
        "(first < 256 || first < table.count) && second < 256 && first < table.count",
    ] {
        assert!(guarded_index(guard).starts_with(UNSAFE_INDEX), "{guard}");
    }
}

/// A bound that every alternative of a disjunction establishes, each in its
/// own form, holds after the join: the arm knows the disjunction and the
/// prover takes each alternative in turn. The failing twin's second
/// alternative establishes no bound on `second`.
#[test]
fn a_bound_every_alternative_establishes_crosses_the_join() {
    for guard in [
        "(first < 128 && second < 128) || (first < 200 && second < 200)",
        "(first < 100 || first < 200) && second < 256",
    ] {
        assert_eq!(guarded_index(guard), "accepted", "{guard}");
    }
    assert!(
        guarded_index("(first < 128 && second < 128) || first < 200").starts_with(UNSAFE_INDEX)
    );
}

/// A literal index is judged like any other: the last slot needs no proof,
/// and one past the end is refused by the checker as an unproved bound that
/// names the index, for a read and for a store alike. Lowering used to
/// refuse the out-of-range literal as an unsupported construct.
#[test]
fn a_literal_index_past_the_extent_is_an_unproved_bound() {
    let literal = |body: &str| {
        verdict(
            &format!(
                r#"
data Table [copy] {{ cells: [u32; 256]; count: u64; }}
machine pick(input: Table) -> u32 {{
    mutable table: Table = input;
    {body}
}}
"#
            ),
            &["pick"],
        )
    };
    assert_eq!(literal("table.cells[255]"), "accepted");
    assert_eq!(literal("table.cells[255] = 1;\n    0"), "accepted");
    for body in ["table.cells[256]", "table.cells[256] = 1;\n    0"] {
        let refused = literal(body);
        assert!(refused.starts_with(UNSAFE_INDEX), "{body}: {refused}");
        assert!(
            refused.contains("cannot prove index `256` is within length 256"),
            "{body}: {refused}"
        );
    }
}

/// A table cell read at a field of `key`, declared as `formal`.
fn keyed_index(formal: &str, body: &str) -> String {
    verdict(
        &format!(
            r#"
data Table [copy] {{ cells: [u32; 256]; count: u64; }}
data Key [copy] {{ slot: u64; other: u64; }}
machine pick(table: @Table, {formal}) -> u32 {{
    {body}
    machine sum(left: u32) -> u32 {{ left }}
    machine none() -> u32 {{ 0 }}
}}
"#
        ),
        &["pick"],
    )
}

/// A guard over fields of a formal crosses its joins: what a formal's
/// storage held at entry is one value for the whole invocation, so a join's
/// predicate may name it as it names a formal. The policy's `fields`
/// indexes by `base.shape` under six conjuncts over fields of references.
#[test]
fn a_guard_over_the_fields_of_a_formal_reaches_its_arm() {
    let arms = |guard: &str, index: &str| {
        format!("transition {guard} {{ true -> sum(table.cells[{index}]), _ -> none() }}")
    };
    for formal in ["key: Key", "key: @Key"] {
        for guard in [
            "key.slot < 256 && key.other < 256",
            "key.slot < 256 && key.other < 256 && key.slot < table.count",
        ] {
            assert_eq!(
                keyed_index(formal, &arms(guard, "key.slot")),
                "accepted",
                "{formal} {guard}"
            );
        }
        // The guard bounds another field than the one that indexes.
        let other = arms("key.other < 256 && key.other < table.count", "key.slot");
        assert!(
            keyed_index(formal, &other).starts_with(UNSAFE_INDEX),
            "{formal}"
        );
    }
    // The entry content is not the field's current content: a store between
    // the guard and the read leaves the read unbounded.
    let stored = |store: &str| {
        keyed_index(
            "input: Key",
            &format!(
                "mutable key: Key = input; let within: bool = key.slot < 256 && key.other < 256;\n    {store}\n    \
                 transition within {{ true -> sum(table.cells[key.slot]), _ -> none() }}"
            ),
        )
    };
    assert_eq!(stored(""), "accepted");
    assert!(stored("key.slot = 300;").starts_with(UNSAFE_INDEX));
}

const PAIR: &str = "data Pair [copy] requires right <= 3, left <= 2 { left: u64; right: u64; }\n";

#[test]
fn a_write_only_input_predicate_is_proved_at_the_call_and_can_expire() {
    let source = "data Cell { value: u32; }
        domain Cell::Before requires self.value == 0;
        machine overwrite(cell: @write Cell) requires cell in Before { cell.value = 73; }
        machine root() { mutable cell: Cell = Cell { value: 0 }; overwrite(@write cell); }";
    assert_eq!(verdict(source, &["root"]), "accepted");
    let bad_input = source.replace("Cell { value: 0 }", "Cell { value: 9 }");
    let wrong = judged(&bad_input, &["root"]);
    assert!(
        matches!(wrong.as_slice(), [Ok(RouteVerdict::Rejected {unproved, ..})] if !unproved.is_empty()),
        "{wrong:?}"
    );
    let bad_return = source.replace(
        "requires cell in Before {",
        "requires cell in Before ensures cell in Before {",
    );
    let wrong = judged(&bad_return, &["root"]);
    assert!(
        matches!(wrong.as_slice(), [Ok(RouteVerdict::Rejected {unproved, ..})] if !unproved.is_empty()),
        "{wrong:?}"
    );
}

#[test]
fn a_write_only_store_restores_a_predicate_helper_over_its_field() {
    let source = "machine bounded(n: i32) -> bool { n <= 60 }
        data Counter requires bounded(self.value) == true { value: i32; }
        machine root(counter: @write Counter, n: i32) requires n <= 60 { counter.value = n; }";
    assert_eq!(verdict(source, &["root"]), "accepted");
    let broken = source.replace("counter.value = n", "counter.value = 61");
    let wrong = judged(&broken, &["root"]);
    assert!(
        matches!(wrong.as_slice(), [Ok(RouteVerdict::Rejected {unproved, ..})] if !unproved.is_empty()),
        "{wrong:?}"
    );
}

#[test]
fn write_only_reborrows_keep_the_parent_access_limit() {
    let source = |outer: &str, inner: &str, lend: &str| {
        format!(
            "machine child(input: {inner}u64) {{}}
machine root(input: {outer}u64) {{ child({lend}$input); }}"
        )
    };
    for outer in ["@mutable ", "@write "] {
        let input = source(outer, "@write ", "@write ");
        assert_eq!(verdict(&input, &["root"]), "accepted", "{input}");
    }
    for (outer, inner, lend) in [
        ("@", "@write ", "@write "),
        ("@write ", "@", "@"),
        ("@write ", "@mutable ", "@mutable "),
    ] {
        let input = source(outer, inner, lend);
        let rejection = verdict(&input, &["root"]);
        assert!(
            rejection.contains("ExclusiveOfShared")
                || rejection.contains("grants write-only access only"),
            "{input}: {rejection}"
        );
    }
}

#[test]
fn a_lowered_field_read_requires_readable_storage() {
    use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
    let typed = frontier_of(
        "machine product_entry() {}",
        "data Item [copy] { value: u64; } machine build_entry(input: @mutable Item) -> u64 { input.value }",
    );
    let mut program = crate::lowering::elaborate_for(
        &typed,
        roster(
            &[symbol(&typed, "build_entry")],
            &[Some(package())],
            source_provenance::DependencyScope::Build,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    let machine = program
        .module
        .machines
        .iter_mut()
        .find(|machine| {
            machine.operations().any(|op| {
                matches!(
                    op.kind,
                    terminal_psi::OperationKind::ScalarStructuralField { .. }
                        | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                )
            })
        })
        .expect("field read lowers to a storage observation");
    machine.structural_parameters[0].access = terminal_psi::StructuralAccess::WriteOnlyBorrow;
    let verdict = judge(Ok(program));
    assert!(
        matches!(&verdict, Ok(RouteVerdict::Rejected {violations, ..})
        if violations.iter().any(|v| v.statement.contains("read stored contents through write-only"))),
        "{verdict:?}"
    );
}

/// A valid incoming value keeps its default-domain obligations when lent.
/// Shared reads and exclusive writes use the same storage predicates; a
/// temporary invalid state must be restored before normal loan handback.
#[test]
fn data_with_requires_is_lent_and_restored_at_loan_handback() {
    let root = |access: &str, body: &str| {
        format!("{PAIR}machine root(pair: {access}Pair) -> u64 {{ {body} }}")
    };
    for access in ["@", "@mutable "] {
        assert_eq!(verdict(&root(access, "pair.left"), &["root"]), "accepted");
    }
    assert_eq!(
        verdict(
            &root("@mutable ", "pair.left = 3; pair.left = 2; pair.left"),
            &["root"]
        ),
        "accepted",
        "the exact field's invariant window closes after a restoring write"
    );
    assert_eq!(
        verdict(&root("@write ", "0u64"), &["root"]),
        "accepted",
        "a write-only loan starts with an established referent"
    );
    assert_eq!(
        verdict(&root("@write ", "pair.left = 2; 0u64"), &["root"]),
        "accepted",
        "the replacement proves the field's bound without loading the old value"
    );
    let coupled = "data Pair [copy] requires left <= 2 && right <= 3 { left: u64; right: u64; }
        machine root(pair: @write Pair, x: u64) requires x <= 2 {
            pair.left = 3; pair.left = x;
        }";
    assert_eq!(verdict(coupled, &["root"]), "accepted");
    let changed = coupled.replace("pair.left = 3;", "pair.right = 4;");
    let rejected = judged(&changed, &["root"]);
    assert!(
        matches!(rejected.as_slice(), [Ok(RouteVerdict::Rejected {unproved, ..})]
        if unproved.iter().any(|failure| matches!(failure.kind,
            terminal_check_tables::obligations::ObligationKind::DataDomain { .. }
        ) && failure.consumed.is_some())),
        "{rejected:?}"
    );
    let observed = verdict(&root("@write ", "pair.left"), &["root"]);
    assert!(observed.contains("write-only"), "{observed}");
    let crash = format!(
        "{PAIR}machine root(pair: @mutable Pair) -> u64 crashes Trap {{ pair.left = 3; crash Trap; }}"
    );
    assert_eq!(
        verdict(&crash, &["root"]),
        "accepted",
        "the existing crash contract may abandon a window without promising survivor safety"
    );
    let gated = judged(
        "data Positive [copy] requires value > 0 { value: u64; }\n\
         machine consume(value: @mutable Positive) -> u64 { 1u64 }\n\
         machine root() -> u64 { mutable value: Positive; consume(@mutable value) }",
        &["root"],
    );
    let [Ok(RouteVerdict::Rejected { unestablished, .. })] = gated.as_slice() else {
        panic!("a zeroed gated value cannot be supplied as an initialized loan: {gated:?}")
    };
    assert!(!unestablished.is_empty(), "{gated:?}");
    let nested = |body: &str| {
        format!(
            "{PAIR}data Wrapper {{ pair: Pair; sibling: u64; }}\n\
         machine root(value: @mutable Wrapper) -> u64 {{ {body} }}"
        )
    };
    assert_eq!(
        verdict(&nested("value.sibling = 9; value.pair.left"), &["root"]),
        "accepted"
    );
    for text in [
        root("@mutable ", "pair.left = 3; 0u64"),
        nested("value.pair.left = 3; value.sibling"),
    ] {
        let verdicts = judged(&text, &["root"]);
        let [
            Ok(RouteVerdict::Rejected {
                formations,
                violations,
                unproved,
                unestablished,
                conflicts,
                exceeded,
            }),
        ] = verdicts.as_slice()
        else {
            panic!("only the actual default-domain handback must reject: {verdicts:?}")
        };
        assert!(
            formations.is_empty()
                && violations.is_empty()
                && unestablished.is_empty()
                && conflicts.is_empty()
                && exceeded.is_empty(),
            "{verdicts:?}"
        );
        let [failure] = unproved.as_slice() else {
            panic!("one changed clause: {unproved:?}")
        };
        assert!(matches!(
            failure.kind,
            terminal_check_tables::obligations::ObligationKind::DataDomain { .. }
        ));
        assert_eq!(failure.cause, UnprovedCause::NoDerivation);
        assert!(
            failure.consumed.is_some(),
            "an actual open window at loan handback"
        );
    }
}

#[test]
fn an_indexed_record_write_keeps_its_stored_scalar_for_domain_checking() {
    let source = r#"
data Placement requires count <= 16 { count: u64; }
data Metadata [copy] { tag: u64; }
data Plan { placements: [Placement; 2]; metadata: Metadata; }
machine read_tag(metadata: @Metadata) -> u64 { metadata.tag }
machine root(plan: @mutable Plan, index: u64) -> u64
requires index < 2 {
    plan.placements[index].count = 1;
    read_tag(@plan.metadata)
}
"#;
    assert_eq!(
        verdict(source, &["root"]),
        "accepted",
        "the selected count remains 1, so its <= 16 requirement still holds"
    );
    let invalid = source.replace("count = 1;", "count = 17;");
    let verdicts = judged(&invalid, &["root"]);
    let [
        Ok(RouteVerdict::Rejected {
            formations,
            violations,
            unproved,
            unestablished,
            conflicts,
            exceeded,
        }),
    ] = verdicts.as_slice()
    else {
        panic!("the out-of-domain count must be refused: {verdicts:?}");
    };
    assert!(
        formations.is_empty()
            && violations.is_empty()
            && unestablished.is_empty()
            && conflicts.is_empty()
            && exceeded.is_empty(),
        "{verdicts:?}"
    );
    assert!(
        !unproved.is_empty()
            && unproved.iter().all(|failure| matches!(
                failure.kind,
                terminal_check_tables::obligations::ObligationKind::DataDomain { .. }
            )),
        "the original count bound must cause the refusal: {unproved:?}"
    );
}

// A public helper's written fields are operational contract information.
// The caller keeps the other field's entry identity without an authored
// guarantee for that untouched field or a private result-summary premise.
#[test]
fn a_call_preserves_only_storage_outside_its_published_write_frame() {
    let source = r#"
public data Pair [copy] { left: u64; right: u64; }
public machine update(pair: @mutable Pair, value: u64) reaches none {
    pair.left = value;
}
machine root(pair: Pair) -> u64
requires pair.right == 9
ensures result == 9
{
    mutable updated_pair: Pair = pair;
    update(@mutable updated_pair, 7);
    updated_pair.right
}
public machine change_owned(pair: Pair) -> Pair
reaches none
ensures result.left == 7
{
    mutable updated_pair: Pair = pair;
    updated_pair.left = 7;
    updated_pair
}
machine owned_result(pair: Pair) -> u64
requires pair.left == 9
ensures result == 9
{
    let returned: Pair = change_owned(pair);
    returned.left
}
"#;
    // A portable artifact needs actual package-owned source. Use the same
    // retained test package loader as the existing provider controls; do not
    // give an anonymous invocation a portable identity after preparation.
    let input = prepared(
        crate::tests::build_purpose::frontier_of(source, "machine build_entry() { }"),
        &["root"],
        terminal_codec::TerminalPublication::Portable,
    );
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(compilation) = &input
    else {
        panic!("the ordinary source preparation must retain its complete compilation")
    };
    assert!(compilation.forms.is_empty() && compilation.witnesses.is_empty());
    let program = compilation.closure.as_ref().unwrap().clone();
    let root = &program.module.machines[0];
    let calls: Vec<_> = root
        .operations()
        .filter_map(|operation| terminal_psi::direct_call_parts(&operation.kind))
        .collect();
    let [call] = calls.as_slice() else {
        panic!("the source contains one actual update call")
    };
    let callee = program.module.machine(call.callee).unwrap();
    let stores: Vec<_> = callee
        .operations()
        .filter_map(|operation| match operation.kind {
            terminal_psi::OperationKind::StructuralScalarFieldStore { field, .. } => Some(field),
            _ => None,
        })
        .collect();
    let [left] = stores.as_slice() else {
        panic!("the helper writes one actual field")
    };
    let declaration = program
        .module
        .types
        .structural_types
        .iter()
        .find(|declaration| declaration.id == callee.structural_parameters[0].structural_type)
        .unwrap();
    let fields = declaration.shape.record_fields().unwrap();
    assert_eq!(
        program.module.identities.text(
            terminal_psi::live_field_by_id(fields, *left)
                .unwrap()
                .identity
        ),
        Some("left")
    );
    assert_eq!(
        callee.contract.published_writes,
        Some(vec![(0, vec![*left])])
    );

    let verdicts = crate::judge_compilation(input);
    let [Ok(RouteVerdict::Accepted(accepted))] = verdicts.as_slice() else {
        panic!("the untouched right field retains its actual entry value: {verdicts:?}")
    };
    accepted.publish().unwrap();
    let encoded = terminal_codec::encode_module(&accepted.elaboration.module).unwrap();
    let received = terminal_codec::decode_module(&encoded).unwrap();
    assert_eq!(
        received
            .machine(call.callee)
            .unwrap()
            .contract
            .published_writes,
        Some(vec![(0, vec![*left])])
    );

    let mut bodyless = terminal_psi::TerminalModule::declarations();
    bodyless
        .execution
        .declaration_contracts
        .push(callee.contract.clone());
    let error = terminal_semantics::borrowed_storage::validate_write_frames(&bodyless).unwrap_err();
    assert_eq!(error.machine, None);
    assert_eq!(
        error.detail,
        "a bodyless contract claims an inferred write frame"
    );

    // A failed descriptor row cannot erase an independent helper's frame.
    // It must still reject a complete-closure request and cannot claim a
    // precise frame of its own, even when its supplied header says otherwise.
    let mut incomplete = received.clone();
    let mut unserved = incomplete.machine(call.callee).unwrap().clone();
    unserved.id = MachineId::new(incomplete.machines.len() as u64 + 1).unwrap();
    let unserved_id = unserved.id;
    unserved.contract.published_writes = None;
    unserved
        .structural_places
        .push(unserved.structural_places[0]);
    incomplete.machines.push(unserved);
    let frames = terminal_semantics::borrowed_storage::inferred_write_frames(&incomplete).unwrap();
    assert_eq!(frames.get(call.callee), Some(&Some(vec![(0, vec![*left])])));
    assert_eq!(frames.get(unserved_id), Some(&None));
    assert!(matches!(
        terminal_semantics::descriptor_results::terminal_reference_graph_from(
            &incomplete, [unserved_id]
        ),
        Err(terminal_semantics::descriptor_results::DescriptorGraphError::IncompleteMachine { machine: id, .. })
            if id == unserved_id
    ));
    let mut dependent = incomplete.clone();
    let mut changed = 0;
    for operation in dependent.machines[0]
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.operations)
    {
        if let terminal_psi::OperationKind::CallUnit { callee, .. } = &mut operation.kind
            && *callee == call.callee
        {
            *callee = unserved_id;
            changed += 1;
        }
    }
    assert_eq!(changed, 1);
    let dependent_frames =
        terminal_semantics::borrowed_storage::inferred_write_frames(&dependent).unwrap();
    assert_eq!(dependent_frames.get(root.id), Some(&None));
    assert_eq!(
        dependent_frames.get(call.callee),
        Some(&Some(vec![(0, vec![*left])]))
    );

    incomplete
        .machines
        .last_mut()
        .unwrap()
        .contract
        .published_writes = Some(Vec::new());
    let error =
        terminal_semantics::borrowed_storage::validate_write_frames(&incomplete).unwrap_err();
    assert_eq!(error.machine, Some(unserved_id));
    assert_eq!(
        error.detail,
        "cannot read the storage used by a body with a published write frame"
    );

    let mut omitted = program.clone();
    omitted
        .module
        .machines
        .iter_mut()
        .find(|machine| machine.id == call.callee)
        .unwrap()
        .contract
        .published_writes = Some(Vec::new());
    let refused = judge(Ok(omitted)).unwrap_err();
    assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    assert_eq!(
        refused.site.in_machine(),
        Some((call.callee, Construct::Machine))
    );
    assert!(
        refused
            .detail
            .contains("published write frame differs from its body"),
        "{refused:?}"
    );
    let mut forged = received.clone();
    forged
        .machines
        .iter_mut()
        .find(|machine| machine.id == call.callee)
        .unwrap()
        .contract
        .published_writes = Some(Vec::new());
    assert!(
        matches!(terminal_codec::decode_module(&terminal_codec::encode_module(&forged).unwrap()),
        Err(terminal_codec::CodecError::MalformedWriteFrame(detail)) if detail.contains("differs from its body")),
        "receiving reconstructs actual writes instead of trusting an empty supplied frame"
    );
    let mut unknown = received.clone();
    unknown
        .machines
        .iter_mut()
        .find(|machine| machine.id == call.callee)
        .unwrap()
        .contract
        .published_writes = None;
    let unknown_bytes = terminal_codec::encode_module(&unknown).unwrap();
    let unknown = terminal_codec::decode_module(&unknown_bytes).unwrap();
    assert_eq!(
        unknown
            .machine(call.callee)
            .unwrap()
            .contract
            .published_writes,
        None,
        "an unknown ceiling does not become a complete empty frame"
    );
    let mut old = encoded.clone();
    old[8..10].copy_from_slice(&260u16.to_le_bytes());
    assert!(matches!(
        terminal_codec::decode_module(&old),
        Err(terminal_codec::CodecError::UnsupportedFormatMarker(260))
    ));

    // Private input writes must not turn a returned record into the old
    // supplied value. The result has its own established contents, even when
    // the helper publishes no outward write to the consumed input storage.
    let owned = crate::judge_compilation(prepared(
        crate::tests::build_purpose::frontier_of(source, "machine build_entry() { }"),
        &["owned_result"],
        terminal_codec::TerminalPublication::Portable,
    ));
    let [
        Ok(RouteVerdict::Rejected {
            unproved,
            formations,
            violations,
            unestablished,
            conflicts,
            exceeded,
        }),
    ] = owned.as_slice()
    else {
        panic!("the changed returned value cannot retain the supplied nine: {owned:?}")
    };
    assert!(
        formations.is_empty()
            && violations.is_empty()
            && unestablished.is_empty()
            && conflicts.is_empty()
            && exceeded.is_empty(),
        "{owned:?}"
    );
    let [failure] = unproved.as_slice() else {
        panic!("one wrong returned-value promise: {owned:?}")
    };
    assert!(matches!(
        failure.kind,
        terminal_check_tables::obligations::ObligationKind::NormalGuarantee { .. }
    ));
    assert_eq!(failure.cause, UnprovedCause::NoDerivation);
    let correct = source.replace(
        "ensures result == 9\n{\n    let returned",
        "ensures result == 7\n{\n    let returned",
    );
    let owned = crate::judge_compilation(prepared(
        crate::tests::build_purpose::frontier_of(&correct, "machine build_entry() { }"),
        &["owned_result"],
        terminal_codec::TerminalPublication::Portable,
    ));
    let [Ok(RouteVerdict::Accepted(accepted))] = owned.as_slice() else {
        panic!("the caller uses the helper's actual returned-value promise: {owned:?}")
    };
    accepted.publish().unwrap();

    let changed = source.replace("pair.left = value;", "pair.right = value;");
    let rejected = crate::judge_compilation(prepared(
        crate::tests::build_purpose::frontier_of(&changed, "machine build_entry() { }"),
        &["root"],
        terminal_codec::TerminalPublication::Portable,
    ));
    let [
        Ok(RouteVerdict::Rejected {
            unproved,
            formations,
            violations,
            unestablished,
            conflicts,
            exceeded,
        }),
    ] = rejected.as_slice()
    else {
        panic!("an overlapping write cannot preserve the original right value: {rejected:?}")
    };
    assert!(
        formations.is_empty()
            && violations.is_empty()
            && unestablished.is_empty()
            && conflicts.is_empty()
            && exceeded.is_empty(),
        "{rejected:?}"
    );
    assert_eq!(unproved.len(), 1, "{rejected:?}");
    assert!(
        matches!(unproved[0].kind, ObligationKind::NormalGuarantee { .. })
            && unproved[0].cause == UnprovedCause::NoDerivation,
        "{rejected:?}"
    );

    let restored = source.replace(
        "pair.left = value;",
        "let saved: u64 = pair.right; pair.right = value; pair.right = saved;",
    );
    let restored = prepared(
        crate::tests::build_purpose::frontier_of(&restored, "machine build_entry() { }"),
        &["update"],
        terminal_codec::TerminalPublication::Portable,
    );
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(restored) = restored
    else {
        panic!("the restoring helper must retain its complete compilation")
    };
    assert!(restored.forms.is_empty() && restored.witnesses.is_empty());
    let restored = restored.closure.unwrap();
    let restoring = &restored.module.machines[0];
    let writes: Vec<_> = restoring
        .operations()
        .filter_map(|operation| match operation.kind {
            terminal_psi::OperationKind::StructuralScalarFieldStore { field, .. } => Some(field),
            _ => None,
        })
        .collect();
    assert_eq!(writes.len(), 2);
    assert_eq!(writes[0], writes[1]);
    assert_eq!(
        restoring.contract.published_writes,
        Some(vec![(0, vec![writes[0]])]),
        "restoring the original value does not erase the two actual write events"
    );
}

// An indexed replacement preserves an intact array's availability even
// after a disjoint sibling moved. It neither reconstructs an unknown hole
// nor supplies the separate bound needed by the actual runtime selector.
#[test]
fn runtime_record_replacement_needs_an_intact_array_and_its_actual_bound() {
    let source = |prefix: &str, bound: u64| {
        format!(
            "data Item {{ value: u64; }}\n\
         data Table {{ items: [Item; 2]; side: Item; }}\n\
         machine root(input: Table, index: u64) -> u64 requires index < {bound} {{ mutable table: Table = input;\n\
             {prefix}\n\
             table.items[index] = Item {{ value: 7 }};\n\
             table.items[index].value\n\
         }}"
        )
    };
    for prefix in ["", "let detached: Item = table.side;"] {
        let verdicts = judged(&source(prefix, 2), &["root"]);
        let [Ok(RouteVerdict::Accepted(accepted))] = verdicts.as_slice() else {
            panic!("an intact array stays available: {prefix}: {verdicts:?}")
        };
        accepted.publish_invocation().unwrap();
        let module = &accepted.elaboration.module;
        let mut forged = module.machines[0].clone();
        terminal_semantics::plain_affine::verify(&forged, &module.types.structural_types).unwrap();
        let store = forged.blocks.iter_mut().flat_map(|block| &mut block.operations).find(|operation| {
            matches!(&operation.kind, terminal_psi::OperationKind::StoreStructuralField { path, .. }
                if path.iter().any(|segment| matches!(segment, terminal_psi::StructuralPathSegment::RuntimeIndex { .. })))
        }).expect("the actual source emits a runtime-indexed record store");
        let stored_at = store.id;
        let terminal_psi::OperationKind::StoreStructuralField { disposition, .. } = &mut store.kind
        else {
            unreachable!()
        };
        assert_eq!(
            *disposition,
            terminal_psi::StructuralStoreDisposition::ReplaceDiscardable
        );
        *disposition = terminal_psi::StructuralStoreDisposition::Vacant;
        assert!(
            matches!(
                terminal_semantics::plain_affine::verify(&forged, &module.types.structural_types),
                Err(terminal_semantics::plain_affine::Error::Malformed {
                    detail: "a vacant store displaces established affine contents",
                    site: Some(terminal_semantics::plain_affine::Site::Operation(at)),
                }) if at == stored_at
            ),
            "source-free receiving reconstructs the disposition instead of trusting the producer tag"
        );
    }
    let missing = judged(
        &source("let detached: Item = table.items[0];", 2),
        &["root"],
    );
    let [
        Ok(RouteVerdict::Rejected {
            formations,
            violations,
            unproved,
            unestablished,
            conflicts,
            exceeded,
        }),
    ] = missing.as_slice()
    else {
        panic!("the inexact store cannot reconstruct a moved element: {missing:?}")
    };
    assert!(
        formations.is_empty()
            && violations.is_empty()
            && unproved.is_empty()
            && conflicts.is_empty()
            && exceeded.is_empty(),
        "{missing:?}"
    );
    assert!(
        unestablished.iter().any(|row| {
            matches!(row.at, Construct::Operation(_))
                && row
                    .detail
                    .contains("an indexed store targets a collection with an open vacancy")
        }),
        "{unestablished:?}"
    );
    let unsafe_index = judged(&source("", 3), &["root"]);
    let [
        Ok(RouteVerdict::Rejected {
            formations,
            violations,
            unproved,
            unestablished,
            conflicts,
            exceeded,
        }),
    ] = unsafe_index.as_slice()
    else {
        panic!("store and read still owe the actual array bound: {unsafe_index:?}")
    };
    assert!(
        formations.is_empty()
            && violations.is_empty()
            && unestablished.is_empty()
            && conflicts.is_empty()
            && exceeded.is_empty(),
        "{unsafe_index:?}"
    );
    assert_eq!(unproved.len(), 2, "the actual store and read bounds");
    assert!(
        unproved.iter().all(|failure| matches!(
            failure.kind,
            terminal_check_tables::obligations::ObligationKind::CollectionRequirement { .. }
        ) && failure.cause == UnprovedCause::NoDerivation),
        "{unproved:?}"
    );
}

const PLACE: &str = r#"
data Place [copy]
    requires (self in Place::One) || ((self in Place::Two) && (self.count >= 1) && (self.count <= 16))
{
    case One(a: u64);
    case Two(b: u64, count: u64);
}
"#;

/// A data `requires` is published with its type, so its conjunctions and
/// disjunctions take Terminal Psi's canonical order, wherever the case test
/// that guards a payload's conjuncts then stands. `NativePlace` in the
/// calling vocabulary states this clause.
#[test]
fn a_data_clause_that_tests_a_case_is_published() {
    let root =
        |place: &str| format!("{PLACE}machine root() -> u64 {{ let place: Place = {place}; 1 }}");
    assert_eq!(verdict(&root("Place::One { a: 1 }"), &["root"]), "accepted");
    assert_eq!(
        verdict(&root("Place::Two { b: 1, count: 16 }"), &["root"]),
        "accepted"
    );
    let outside = verdict(&root("Place::Two { b: 1, count: 17 }"), &["root"]);
    assert!(outside.starts_with("cannot prove"), "{outside}");
}

// An abstract operation can name a boundary whose Calling policy is real
// compile-time code. The check form publishes that policy in its own scope;
// its bodyless requirement remains a logical declaration.
#[test]
fn generic_calling_policies_publish_in_their_own_proof_scope() {
    use terminal_psi::TargetMachineCallable;
    let source = typed_hosted_policy(
        r#"
Policy satisfies |abi|::CallingPolicy {
    machine plan(signature: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {
        let plan: |abi|::BoundaryEntryPlan;
        |abi|::BoundaryPlanResult::Accepted { plan: plan }
    }
}
boundary trait Service: |abi|::Calling<Policy> {
    machine read() -> u32 reaches none;
}
trait Operations {
    machine apply() -> u32 reaches Service;
}
machine entry<const Selected: Operations>() -> u32
reaches Service { Selected::apply() }
"#,
    );
    let source = crate::prepare_fixture(source);
    let typed = source.trees();
    let form =
        crate::lowering::elaborate_generic(typed, crate::tests::boundary_calls::entry(typed))
            .expect("publish the generic form's actual Calling declarations");
    assert!(!form.module.interfaces.calling_policy_requests.is_empty());
    assert!(!form.module.interfaces.service_schemas.is_empty());
    assert!(
        form.module.interfaces.program_entry_contracts.is_empty(),
        "the check form does not borrow the primary entry nomination"
    );
    assert!(
        !form.conformance_witnesses.is_empty(),
        "the source policy's real conformance still requires checking"
    );
    let scope = &form.module.scalars.scalar_applications.proof_scope;
    for (position, machine) in form.module.machines.iter().enumerate() {
        if form
            .tables
            .machines
            .get(machine.id)
            .is_some_and(|table| !table.obligations.is_empty())
        {
            let declaration =
                terminal_psi::ProofDeclarationId(u32::try_from(position + 1).unwrap());
            assert!(
                scope
                    .plan
                    .symbols
                    .span(scope.plan.obligation_owners)
                    .unwrap()
                    .contains(&declaration),
                "source publication preserves every actual proof-obligation owner"
            );
        }
    }
    for request in &form.module.interfaces.calling_policy_requests {
        for instance in request.instances.as_ref().unwrap() {
            let declaration = *instance.policy_declaration.as_ref().unwrap();
            let TargetMachineCallable::Machine(policy) = *instance.policy.as_ref().unwrap() else {
                panic!("the source policy has an actual machine body")
            };
            let actual = form
                .module
                .machine(policy)
                .unwrap()
                .declaration
                .as_ref()
                .unwrap();
            assert!(matches!(scope.declaration(declaration),
                Some(terminal_psi::ProofScopeDeclaration::Callable(checked)) if checked == actual));
            assert!(
                scope
                    .calls
                    .machines()
                    .iter()
                    .any(|(_, row)| row.machine == declaration)
            );
        }
    }
    assert!(!form.requirements.is_empty());
    for requirement in &form.requirements {
        let logical = form.module.machine(*requirement).unwrap();
        assert!(logical.blocks.is_empty() && logical.declaration.is_none());
        assert!(
            !scope
                .callables
                .iter()
                .any(|(_, association)| matches!(association,
            terminal_psi::ProofCallableAssociation::Callable { callable, .. }
                if *callable == TargetMachineCallable::Machine(*requirement)))
        );
    }
    assert!(
        scope
            .declarations
            .iter()
            .any(|(_, row)| matches!(row, terminal_psi::ProofScopeDeclaration::Unavailable(_)))
    );
}

fn selected_kernel_provider(source: &str) -> terminal_psi::TerminalModule {
    let accepted = crate::tests::provider_supplies::checked_provider_closure(
        source,
        "entry",
        Some(("Kernel", "NativeKernel")),
    );
    accepted.publish().expect("stage 06 publication");
    let mut module = accepted.elaboration.module;
    let [candidate] = module.interfaces.provider_candidates.as_slice() else {
        panic!("expected one published checked provider candidate");
    };
    let [schema] = module.interfaces.service_schemas.as_slice() else {
        panic!("expected one published service schema");
    };
    let package = crate::tests::build_purpose::package();
    module
        .interfaces
        .provider_selections
        .push(terminal_psi::TerminalProviderSelection {
            target: "linux_x86_64".to_owned(),
            composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
            schema_declaration: schema.declaration,
            schema_application: schema.application,
            provider_declaration: candidate.provider_declaration.identity(),
            provider_identity: candidate.provider_identity,
            provider_application: None,
            provider_package: Some(package),
            provider_custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(
                package,
            ),
        });

    module
}

#[test]
fn selected_provider_consumes_a_linear_argument_without_losing_its_write_frame() {
    use terminal_semantics::descriptor_results::{ProviderWriteEffect, boundary_call_write_effect};
    let mut module = selected_kernel_provider(
        r"
public data Ticket [linear] { number: u64; }
public boundary trait Kernel {
    machine release(ticket: Ticket) reaches none;
}
public NativeKernel satisfies Kernel {
    machine release(ticket: Ticket) reaches none {
        let { number } = ticket;
        let _unused: u64 = number;
    }
}
machine entry(ticket: Ticket) reaches Kernel {
    Kernel::release(ticket);
}
",
    );
    let effect = |module: &terminal_psi::TerminalModule| {
        for caller in &module.machines {
            for operation in caller.operations() {
                if let terminal_psi::OperationKind::BoundaryCall {
                    completion_receipts,
                    ..
                } = &operation.kind
                    && !completion_receipts.is_empty()
                {
                    return boundary_call_write_effect(module, caller, operation);
                }
            }
        }
        panic!("the release must consume the ticket with a receipt");
    };
    let provider = module.interfaces.provider_candidates[0].candidate;
    assert_eq!(
        effect(&module),
        ProviderWriteEffect::CheckedProvider(provider)
    );
    let bytes = terminal_codec::encode_module(&module).unwrap();
    let received = terminal_codec::decode_module(&bytes).unwrap();
    assert_eq!(
        effect(&received),
        ProviderWriteEffect::CheckedProvider(provider)
    );

    let mut open = received;
    let boundary = module.interfaces.provider_candidates[0].boundary;
    let declaration = open
        .interfaces
        .boundary_machines
        .iter_mut()
        .find(|row| row.id == boundary)
        .unwrap();
    declaration.service_reach_is_installation_bound = true;
    assert_eq!(effect(&open), ProviderWriteEffect::Opaque);

    // An unselected candidate cannot supply the call's write effects.
    module.interfaces.provider_selections.clear();
    assert_eq!(effect(&module), ProviderWriteEffect::Opaque);
}

#[test]
fn blocking_selected_checked_provider_write_frame_round_trips_on_wire() {
    let source = r"
public data Box [copy] { value: u64; }
public boundary trait Kernel {
    machine wait(target: @Box, now: u64) -> u64 reaches none blocks?;
}
public NativeKernel satisfies Kernel {
    machine wait(target: @Box, now: u64) -> u64 reaches none blocks? {
        now
    }
}
machine available(target: @mutable Box, now: u64) -> u64 reaches Kernel blocks? {
    blocks? Kernel::wait(@$target, now)
}
machine poll(target: @mutable Box, now: u64) -> u64 reaches Kernel blocks? {
    blocks? available(target, now)
}
machine entry() -> u64 reaches Kernel blocks? {
    mutable target: Box = Box { value: 1 };
    blocks? poll(@mutable target, 7)
}
";
    let module = selected_kernel_provider(source);
    let candidate = &module.interfaces.provider_candidates[0];
    let candidate_machine = candidate.candidate;
    // Post-discharge analysis still resolves the uniquely selected checked
    // provider body for descriptor replay.
    let (available_machine, wait_op) = module
        .machines
        .iter()
        .find_map(|machine| {
            machine
                .operations()
                .find(|op| {
                    matches!(
                        op.kind,
                        terminal_psi::OperationKind::BoundaryCall { boundary, .. }
                            if boundary == candidate.boundary
                    )
                })
                .map(|op| (machine, op))
        })
        .expect("available calls Kernel::wait");
    assert_eq!(
        terminal_semantics::descriptor_results::boundary_call_write_effect(
            &module,
            available_machine,
            wait_op,
        ),
        terminal_semantics::descriptor_results::ProviderWriteEffect::CheckedProvider(
            candidate_machine
        )
    );

    // Write-frame validation and wire decoding must stay invariant to
    // post-discharge provider_candidates publication.
    terminal_semantics::borrowed_storage::validate_write_frames(&module)
        .expect("validate_write_frames must agree with Stage 05/06");
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone())
        .expect("closed terminal module encoding");
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
            .expect("wire decode validate_write_frames must agree with Stage 05/06");
    assert_eq!(received.semantic_bytes(), closed.semantic_bytes());

    // Negative control: tampering with a published write frame is still rejected.
    let mut tampered = module;
    let poll = tampered
        .machines
        .iter_mut()
        .find(|machine| {
            machine
                .contract
                .published_writes
                .as_ref()
                .is_some_and(|writes| !writes.is_empty())
        })
        .expect("poll carries the conservative parameter write ceiling for available");
    let poll_id = poll.id;
    poll.contract.published_writes = Some(Vec::new());
    let error = terminal_semantics::borrowed_storage::validate_write_frames(&tampered)
        .expect_err("tampered published write frame must be refused");
    assert_eq!(error.machine, Some(poll_id));
    assert_eq!(error.detail, "published write frame differs from its body");
}
