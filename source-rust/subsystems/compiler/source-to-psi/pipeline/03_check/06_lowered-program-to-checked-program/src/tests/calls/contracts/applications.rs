//! Applied source data must arrive through ordinary parsing and typing. A
//! manually supplied closed-row marker does not establish this producer path.

use crate::source_state::data::DataMember;
use crate::tests::*;
use std::sync::Arc;
use typed_trees::data_applications;

fn source_program(payload: &str) -> crate::source_state::TypedTrees {
    source_program_in_scope(payload, true)
}

fn source_program_in_scope(
    payload: &str,
    bundled_optional: bool,
) -> crate::source_state::TypedTrees {
    // Schema uses the actual bundled Optional, not a new local generic
    // declaration. Keep the full file, including its open generic proof.
    let optional = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/types/option.omg"
    ));
    let declaration = if bundled_optional {
        "use {omega}/language/core/types/option.omg;"
    } else {
        optional
    };
    let option = if bundled_optional {
        "|option|::Optional"
    } else {
        "Optional"
    };
    let text = format!(
        r#"
{declaration}
data Applied {{
    small: {option}<u32>;
    identity: {option}<u64>;
    nested: {option}<{option}<u64>>;
}}
machine entry() -> Applied {{
    Applied {{
        small: {option}::Some {{ value: 1u32 }},
        identity: {option}::Some {{ value: {payload} }},
        nested: {option}::Some {{ value: {option}::Some {{ value: 9u64 }} }}
    }}
}}
"#
    );
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add("applications/source.omg".into(), text.clone())
        .source_id;
    let core = bundled_optional.then(|| {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../../../../../source/library/core");
        sources
            .add_with_metadata(
                root.join("types/option.omg"),
                optional.into(),
                root,
                None,
                source_admission::SourceOrigin::Toolchain,
            )
            .source_id
    });
    let tokens = crate::frontend_fixture::Lexer::new(&text)
        .tokenize()
        .unwrap();
    let mut syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
    if let Some(core) = core {
        let tokens = crate::frontend_fixture::Lexer::new(optional)
            .tokenize()
            .unwrap();
        crate::frontend_fixture::parse(&mut syntax, core, &tokens).unwrap();
    }
    let resolved =
        crate::resolution::test_support::resolve_complete(crate::resolution::ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources)),
            top_level_bindings: core
                .map(|core| {
                    crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                        source, core, "option",
                    )
                })
                .into_iter()
                .collect(),
            retained_base: None,
        })
        .unwrap();
    crate::typing::lower_symbol_resolved_trees(&resolved).unwrap()
}

#[test]
fn source_applications_prepare_substituted_cases_before_checked_construction() {
    let typed = source_program("7u64");
    let applied = typed
        .data_definitions()
        .iter()
        .find(|data| data.name.as_str() == "Applied")
        .unwrap();
    let optional = typed
        .data_definitions()
        .iter()
        .find(|data| data.name.as_str() == "Optional")
        .unwrap();
    assert_eq!(
        typed.symbols.symbol_source_origin(optional.symbol),
        Some(source_admission::SourceOrigin::Toolchain)
    );
    assert_eq!(
        typed.symbols.symbol_source_origin(applied.symbol),
        Some(source_admission::SourceOrigin::User)
    );
    let mut open_applications = 0;
    let mut open_reference = None;
    for (reference, node) in typed.type_reference_table.type_reference_rows_from(0) {
        let crate::source_state::types::TypeReferenceNode::Generic { base_symbol, .. } = node
        else {
            continue;
        };
        if *base_symbol != optional.symbol
            || crate::source_state::domain::index_argument_is_closed(&typed, reference)
        {
            continue;
        }
        let view = typed
            .data_application_definition(reference)
            .expect("an open receiving application still retains its substituted field metadata");
        assert_eq!(view.generic_instance, Some(reference));
        assert!(typed.closed_data_definition(reference).is_none());
        open_applications += 1;
        open_reference = Some(reference);
    }
    assert!(
        open_applications > 0,
        "the actual core zero_is_none proof retains an open tuple"
    );
    let fields: Vec<_> = typed
        .data_members(applied)
        .iter()
        .map(|member| {
            let DataMember::Field(field) = member else {
                panic!("source record field")
            };
            field.type_reference
        })
        .collect();
    assert_eq!(fields.len(), 3);
    let mut prepared_again = typed.clone();
    let retained_members = prepared_again.data_members.len();
    let retained_payloads = prepared_again.data_payload_fields.len();
    for reference in &fields {
        assert!(data_applications::prepare(&mut prepared_again, *reference).unwrap());
    }
    assert!(
        !data_applications::prepare(
            &mut prepared_again,
            open_reference.expect("the parsed generic core application"),
        )
        .unwrap()
    );
    assert_eq!(prepared_again.data_members.len(), retained_members);
    assert_eq!(prepared_again.data_payload_fields.len(), retained_payloads);
    for reference in &fields {
        let retained = typed
            .closed_data_definition(*reference)
            .expect("the source producer retains each actual application");
        assert_eq!(retained.symbol, optional.symbol);
        assert_eq!(retained.generic_instance, Some(*reference));
        assert!(retained.type_parameters.is_empty());
        assert_eq!(retained.properties, optional.properties);
        assert_eq!(retained.requires_facts, optional.requires_facts);
        let DataMember::Variant(some) = &typed.data_members(retained)[1] else {
            panic!("Some case")
        };
        assert_eq!(typed.data_payload_fields(some).len(), 1);
    }
    let entry = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "entry")
        .unwrap()
        .symbol;
    let optional_symbol = optional.symbol;
    let typed = crate::prepare_fixture(typed);
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::lowering::Compilation {
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[None],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            calling: None,
            providers: None,
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("fixture must lower to checker input");
    let mut verdicts = crate::judge_compilation(prepared.program);
    assert_eq!(verdicts.len(), 1);
    let verdict = verdicts.remove(0).unwrap();
    let RouteVerdict::Accepted(_) = verdict else {
        panic!("{verdict:?}")
    };
    let records: Vec<_> = prepared.source.forms[0]
        .as_ref()
        .expect("accepted primary form retains its source correspondence")
        .records
        .iter()
        .filter(|record| record.declaration == optional_symbol)
        .collect();
    assert_eq!(
        records.len(),
        3,
        "u32, u64 and finite nested applications stay distinct"
    );
    assert!(records.iter().all(|record| {
        record
            .application
            .as_ref()
            .is_some_and(|application| application.substitutions.len() == 1)
    }));
    assert_ne!(records[0].record, records[1].record);
}

#[test]
fn source_application_cannot_change_its_payload_type() {
    let typed = crate::prepare_fixture(source_program("true"));
    let entry = typed
        .trees()
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "entry")
        .unwrap()
        .symbol;
    let verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,

                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[None],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    assert!(
        matches!(verdicts.as_slice(), [Ok(RouteVerdict::Rejected { violations, .. })]
        if matches!(violations.as_slice(), [violation] if violation.statement.contains("requires `Optional` with `T = u64`, but this value carries `bool`"))),
        "{verdicts:?}"
    );
}

/// `Optional` declared in the program's own source, so the full check of the
/// program owes the declaration itself and not only its applications. The
/// declaration is read as written; each application is judged where a type
/// applies it, so the twin that stores a `bool` in an `Optional<u64>` is
/// still refused at that field, and not accepted.
#[test]
fn a_local_generic_data_template_is_read_and_judged_where_it_is_applied() {
    for (payload, accepted) in [("7u64", true), ("true", false)] {
        let typed = crate::prepare_fixture(source_program_in_scope(payload, false));
        let optional = typed
            .trees()
            .data_definitions()
            .iter()
            .find(|data| data.name.as_str() == "Optional")
            .unwrap();
        assert_eq!(
            typed.trees().symbols.symbol_source_origin(optional.symbol),
            Some(source_admission::SourceOrigin::User)
        );
        let entry = typed
            .trees()
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "entry")
            .unwrap()
            .symbol;
        let verdicts = crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &typed,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[entry],
                    subjects: &[None],
                    purpose: source_provenance::DependencyScope::Product,
                    selected: &[],
                    bindings: &[],
                    supplies: &[],
                },
                terminal_codec::TerminalPublication::Invocation,
            )
            .expect("fixture must lower to checker input")
            .program,
        );
        // The first verdict is the program's closed bodies, `entry` with
        // its three applications among them. Each generic machine of the
        // pasted file has a verdict of its own after it, and one of those
        // is refused for a contract this route does not read; none is
        // refused for the data declaration any more.
        let closed = match verdicts.first() {
            Some(Ok(RouteVerdict::Accepted(_))) => accepted,
            Some(Ok(RouteVerdict::Rejected { violations, .. })) => {
                !accepted
                    && matches!(violations.as_slice(), [violation] if violation.statement.contains("requires `Optional` with `T = u64`, but this value carries `bool`"))
            }
            _ => false,
        };
        let declaration_refused = verdicts.iter().any(|verdict| {
            matches!(verdict, Ok(RouteVerdict::FallBack(refused))
                if refused.detail.contains("generic data"))
        });
        assert!(closed && !declaration_refused, "{payload}: {verdicts:?}");
    }
}
