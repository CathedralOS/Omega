// Unit tests for stage 00–01 batch paging, error precedence, coordinate validation, and canonical file ordering.

use super::*;
use diagnostics::{
    DiagnosticStage, DriverRefusalKind, LexRefusalKind, ParseRefusalKind, RefusalKind,
};
use source_text::SourceId;

fn parse(
    loaded: LoadedSources,
    first_page: u32,
    independent_units: bool,
) -> Result<(Vec<SyntaxTrees>, ParsedSources), Vec<Diagnostic>> {
    parse_with_timings(
        loaded,
        first_page,
        independent_units,
        &mut CompileTimings::default(),
    )
}

fn parse_with_timings(
    loaded: LoadedSources,
    first_page: u32,
    independent_units: bool,
    timings: &mut CompileTimings,
) -> Result<(Vec<SyntaxTrees>, ParsedSources), Vec<Diagnostic>> {
    let mut pages = Vec::new();
    let mut files = Vec::new();
    let layout = if independent_units {
        Layout::Independent
    } else {
        Layout::Shared
    };
    batch::for_each_page(loaded, first_page, layout, timings, |syntax, parsed| {
        pages.push(std::mem::take(syntax));
        files.extend(parsed);
    })?;
    let mut sources = arena::Arena::with_capacity(files.len());
    let batch = sources.insert_many(files);
    Ok((pages, ParsedSources { sources, batch }))
}

fn loaded(texts: &[&str]) -> LoadedSources {
    texts
        .iter()
        .enumerate()
        .map(|(index, text)| LoadedSource {
            source_id: SourceId(index),
            path: std::path::PathBuf::from(format!("source-{index}.omg")).into_boxed_path(),
            source: source_files::SlabStr::from(*text),
            ..Default::default()
        })
        .collect()
}

#[test]
fn stage_batch_preserves_lexical_error_priority_and_source_order() {
    for (texts, expected_path) in [
        (vec!["machine", "\"unterminated"], "source-1.omg"),
        (
            vec!["machine", "data Good {}", "\"unterminated"],
            "source-2.omg",
        ),
    ] {
        let actual = parse(loaded(&texts), 1, false).unwrap_err();
        assert_eq!(actual.len(), 1);
        assert_eq!(actual[0].stage, Some(DiagnosticStage::Lexing));
        assert_eq!(
            actual[0].refusal_kind,
            Some(RefusalKind::Lex(LexRefusalKind::UnterminatedStringLiteral))
        );
        assert!(
            actual[0]
                .message
                .starts_with(&format!("{expected_path}:1:1:")),
            "{}",
            actual[0].message
        );
    }
    let actual = parse(loaded(&["machine", "data"]), 1, false).unwrap_err();
    assert_eq!(actual.len(), 1);
    assert_eq!(actual[0].stage, Some(DiagnosticStage::Parsing));
    assert_eq!(
        actual[0].refusal_kind,
        Some(RefusalKind::Parse(ParseRefusalKind::UnexpectedEnd))
    );
    assert!(
        actual[0].message.starts_with("source-0.omg:1:8:"),
        "{}",
        actual[0].message
    );
}

#[test]
fn discovery_preserves_failure_priority_across_recycled_pages() {
    for mut timings in [CompileTimings::default(), CompileTimings::enabled()] {
        let mut failure = |texts: &[&str]| {
            let errors = SourceInput(loaded(texts))
                .into_parsed_units(&mut timings)
                .unwrap_err();
            assert_eq!(errors.len(), 1);
            errors.into_iter().next().unwrap()
        };
        let parse = failure(&["", "machine", "", "data", "", ""]);
        assert_eq!(parse.stage, Some(DiagnosticStage::Parsing));
        assert_eq!(
            parse.refusal_kind,
            Some(RefusalKind::Parse(ParseRefusalKind::UnexpectedEnd))
        );
        assert!(parse.message.starts_with("source-1.omg:1:8:"));
        let lex = failure(&["", "machine", "\"first", "\"second", "", ""]);
        assert_eq!(lex.stage, Some(DiagnosticStage::Lexing));
        assert_eq!(
            lex.refusal_kind,
            Some(RefusalKind::Lex(LexRefusalKind::UnterminatedStringLiteral))
        );
        assert!(lex.message.starts_with("source-2.omg:1:1:"));
    }
}

#[test]
fn stage_batch_preserves_page_identity_metadata_and_owned_literals() {
    const FIRST_PAGE: u32 = 5;
    let texts = (0..97)
        .map(|index| format!("const Text{index}: [u8] = \"value\\n{index}\";"))
        .collect::<Vec<_>>();
    let input = loaded(&texts.iter().map(String::as_str).collect::<Vec<_>>());
    let mut timings = CompileTimings::enabled();
    let (actual_pages, actual_sources) =
        parse_with_timings(input, FIRST_PAGE, false, &mut timings).unwrap();
    assert_eq!(timings.phases().len(), 2);
    assert_eq!(
        timings.phases()[0].phase.as_ref(),
        "Psi 00: SourceFiles -> TokenStreams"
    );
    assert_eq!(timings.phases()[0].input_kind, Some("bytes"));
    assert_eq!(timings.phases()[0].output_kind, Some("tokens"));
    assert!(timings.phases()[0].input_units.unwrap_or(0) > 0);
    assert!(timings.phases()[0].output_units.unwrap_or(0) > 0);
    assert_eq!(
        timings.phases()[1].phase.as_ref(),
        "Psi 01: TokenStreams -> SyntaxTrees"
    );
    assert_eq!(timings.phases()[1].input_kind, Some("tokens"));
    assert_eq!(timings.phases()[1].output_kind, Some("syntax_nodes"));
    assert_eq!(
        timings.phases()[1].input_units,
        timings.phases()[0].output_units
    );
    assert!(timings.phases()[1].output_units.unwrap_or(0) > 0);
    let records = actual_sources.sources.span_or_empty(actual_sources.batch);
    assert_eq!(records.len(), texts.len());
    for (index, source) in records.iter().enumerate() {
        assert_eq!(source.source_id, SourceId(index));
        assert_eq!(
            source.path.as_ref(),
            std::path::Path::new(&format!("source-{index}.omg"))
        );
        let [root] = source.root_items.as_slice() else {
            panic!("expected one constant in {}", source.path.display());
        };
        let page = &actual_pages[(root.generation() - FIRST_PAGE) as usize];
        let syntax_trees::item::Item::Const(constant) = page.root_item(*root) else {
            panic!("expected a constant in {}", source.path.display());
        };
        assert_eq!(constant.name.source_span().source_id, source.source_id);
        assert_eq!(constant.name.as_str(page), format!("Text{index}"));
        let syntax_trees::expression::ExpressionNode::String(bytes) =
            page.expressions.expression(constant.initializer)
        else {
            panic!("expected decoded byte string in {}", source.path.display());
        };
        assert_eq!(bytes.as_ref(), format!("value\n{index}").as_bytes());
    }
    let units = parse(loaded(&["data First {}", "data Second {}"]), 1, true)
        .unwrap()
        .0;
    assert_eq!(units.len(), 2);
    assert_eq!(units[0].root_item_handles()[0].generation(), 1);
    assert_eq!(units[1].root_item_handles()[0].generation(), 2);
}

#[test]
fn stage_batch_validates_page_directory_coordinates_and_parallel_order() {
    for independent in [false, true] {
        let error = parse(LoadedSources::default(), 0, independent).unwrap_err();
        assert_eq!(
            error[0].refusal_kind,
            Some(RefusalKind::Driver(DriverRefusalKind::SourcePageOverflow))
        );
        for first_page in [1, u32::MAX] {
            let (pages, sources) =
                parse(LoadedSources::default(), first_page, independent).unwrap();
            assert!(pages.is_empty());
            assert!(sources.sources.span_or_empty(sources.batch).is_empty());
        }
    }
    let (pages, sources) = parse(loaded(&["data Only {}"]), u32::MAX, false).unwrap();
    assert_eq!(pages.len(), 1);
    assert_eq!(sources.sources.span_or_empty(sources.batch).len(), 1);

    let overflow = parse(loaded(&["data First {}", "data Second {}"]), u32::MAX, true).unwrap_err();
    assert_eq!(
        overflow[0].refusal_kind,
        Some(RefusalKind::Driver(DriverRefusalKind::SourcePageOverflow))
    );

    let budget = worker_budget::ExecutionBudget::with_workers(1).unwrap();
    let (pages, sources) =
        budget.run(|| parse(loaded(&["", "", "", "", ""]), u32::MAX, false).unwrap());
    assert_eq!(pages.len(), 1);
    assert_eq!(sources.sources.span_or_empty(sources.batch).len(), 5);

    let parallel_texts: Vec<String> = (0..16)
        .map(|position| {
            let padding = if position == 0 {
                "/* padding */".repeat(5_000)
            } else {
                String::new()
            };
            format!("{padding} data Item{position} {{}}")
        })
        .collect();
    let budget = worker_budget::ExecutionBudget::with_workers(4).unwrap();
    let (pages, sources) = budget.run(|| {
        parse(
            loaded(
                &parallel_texts
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
            ),
            1,
            true,
        )
        .unwrap()
    });
    assert_eq!(pages.len(), 16);
    for (position, source) in sources
        .sources
        .span_or_empty(sources.batch)
        .iter()
        .enumerate()
    {
        assert_eq!(source.source_id, SourceId(position));
        let root = source.root_items[0];
        let syntax = &pages[(root.generation() - 1) as usize];
        let syntax_trees::item::Item::Data(data) = syntax.root_item(root) else {
            panic!("data root")
        };
        assert_eq!(data.name.as_str(syntax), format!("Item{position}"));
    }
}

#[test]
fn large_batches_keep_the_last_page() {
    let budget = worker_budget::ExecutionBudget::with_workers(8).unwrap();
    for (independent, width, page_count) in [(false, 97, 1), (true, 1, 97)] {
        let first_page = u32::MAX - page_count + 1;
        let (pages, sources) =
            budget.run(|| parse(loaded(&["data Item {}"; 97]), first_page, independent).unwrap());
        assert_eq!(pages.len(), page_count as usize);
        let records = sources.sources.span_or_empty(sources.batch);
        assert_eq!(records.len(), 97);
        for (index, record) in records.iter().enumerate() {
            assert_eq!(
                record.root_items[0].generation(),
                first_page + (index / width) as u32
            );
        }
    }
}

#[test]
fn discovery_headers_are_file_local_and_record_roundtrips_rederive_them() {
    let input = loaded(&[
        "use foo.omg as foo; machine build() {}",
        "data BuildPlan {}",
        "machine sample(value: f64) {}",
        "machine another() {}",
    ]);
    let headers = SourceInput(input)
        .into_parsed_units(&mut CompileTimings::default())
        .unwrap();
    assert_eq!(headers.len(), 4);
    assert!(headers[0].simple_build_entry());
    assert_eq!(headers[0].imports.len(), 1);
    assert_eq!(headers[0].free_machines("build").count(), 1);
    assert!(headers[1].imports.is_empty());
    assert!(!headers[1].simple_build_entry());
    assert!(!headers[1].uses_floats());
    assert!(headers[2].uses_floats());
    assert!(!headers[2].simple_build_entry());
    assert!(headers[3].simple_build_entry());
    for (index, header) in headers.iter().enumerate() {
        let source = SourceId(123 + index);
        let declarations: Vec<_> = header.declarations(source).collect();
        assert_eq!(declarations.len(), 1);
        let declaration = declarations[0];
        assert_eq!(declaration.span.source_id, source);
        let bytes = record_storage::encode(header, Default::default()).unwrap();
        let decoded: RetainedSourceParse =
            record_storage::decode(&bytes, Default::default()).unwrap();
        assert_eq!(header, &decoded);
    }
}

#[test]
fn selected_files_keep_equal_keys_in_capture_order_and_roots_in_file_order() {
    let mut files = crate::source_inputs::SourceMap::default();
    for index in 0..67 {
        // Two occurrences of a path have the same canonical key.
        let name = if index == 66 { 0 } else { index };
        files.add(
            format!("file{name:02}.omg").into(),
            format!("data First{index} {{}} data Second{index} {{}}"),
        );
    }
    let capture = |ids: &[usize]| {
        SourceInput(
            ids.iter()
                .map(|&index| {
                    let file = files.get(SourceId(index)).unwrap();
                    LoadedSource {
                        source_id: file.source_id,
                        path: file.path.clone(),
                        source: file.source.clone(),
                        origin: Some(file.origin),
                        scope: file.dependency_scope,
                    }
                })
                .collect(),
        )
    };
    // Reverse capture also exercises a duplicate-check word beyond the first.
    let mut ids: Vec<_> = (0..67).rev().collect();
    ids.swap(2, 3); // Include a cycle longer than a transposition.
    let mut syntax = SourceSyntax::default();
    capture(&ids)
        .append_with_toolchain_store(&mut syntax, &mut Default::default())
        .unwrap();
    assert_eq!(syntax.trees.syntax_node_count(), 0);
    assert_eq!(syntax.deferred.len(), ids.len());
    let mut ordered = syntax.take_selected_items(&files).unwrap();
    syntax
        .materialize_deferred(&files, &mut ordered, &mut Default::default())
        .unwrap();
    let expected = std::iter::once(66).chain(0..66);
    assert!(ordered.iter().map(|(id, _)| id.0).eq(expected));
    assert!(
        syntax.trees.root_item_handles().iter().copied().eq(ordered
            .iter()
            .flat_map(|(_, items)| items.handles.iter().copied()))
    );

    ids[66] = 65;
    let mut duplicate = SourceSyntax::default();
    capture(&ids)
        .append_with_toolchain_store(&mut duplicate, &mut Default::default())
        .unwrap();
    let error = duplicate.take_selected_items(&files).unwrap_err();
    assert!(error[0].message.contains("file65.omg does not match"));
}

#[test]
fn parallel_independent_pages_preserves_order_generations_timings_and_error_precedence() {
    let padding = "/* multi-lane byte budget padding */ ".repeat(600);
    let mut texts: Vec<String> = (0..24)
        .map(|index| format!("{padding} const Val{index}: [u8] = \"item-{index}\";"))
        .collect();
    let budget = worker_budget::ExecutionBudget::with_workers(8).unwrap();
    let mut timings = CompileTimings::enabled();
    let results = budget.run(|| {
        batch::map_independent_pages(
            loaded(&texts.iter().map(String::as_str).collect::<Vec<_>>()),
            11,
            &mut timings,
            |syntax, parsed| {
                let [root] = parsed.root_items.as_slice() else {
                    panic!("expected one constant root");
                };
                let generation = root.generation();
                let syntax_trees::item::Item::Const(constant) = syntax.root_item(*root) else {
                    panic!("expected const item");
                };
                (
                    parsed.source_id,
                    generation,
                    constant.name.as_str(syntax).to_owned(),
                )
            },
        )
        .unwrap()
    });
    assert_eq!(results.len(), 24);
    for (index, (source_id, generation, name)) in results.into_iter().enumerate() {
        assert_eq!(source_id, SourceId(index));
        assert_eq!(generation, 11 + index as u32);
        assert_eq!(name, format!("Val{index}"));
    }
    assert_eq!(timings.phases().len(), 2);
    assert!(timings.phases()[0].output_units.unwrap_or(0) > 0);
    assert!(timings.phases()[1].output_units.unwrap_or(0) > 0);

    // Negative twin 1: a later-file lexical failure outranks an earlier-file parse failure
    // even when files are distributed across distinct LPT worker lanes.
    let mut lex_over_parse = texts.clone();
    lex_over_parse[1] = format!("{padding} machine");
    lex_over_parse[19] = format!("{padding} \"unterminated");
    let lex_err = budget
        .run(|| {
            batch::map_independent_pages(
                loaded(
                    &lex_over_parse
                        .iter()
                        .map(String::as_str)
                        .collect::<Vec<_>>(),
                ),
                1,
                &mut CompileTimings::default(),
                |_, _| (),
            )
        })
        .unwrap_err();
    assert_eq!(lex_err.len(), 1);
    assert_eq!(lex_err[0].stage, Some(DiagnosticStage::Lexing));
    assert!(lex_err[0].message.starts_with("source-19.omg:"));

    // Negative twin 2: among parse failures across lanes, the earliest file index wins.
    texts[5] = format!("{padding} machine");
    texts[17] = format!("{padding} data");
    let parse_err = budget
        .run(|| {
            batch::map_independent_pages(
                loaded(&texts.iter().map(String::as_str).collect::<Vec<_>>()),
                1,
                &mut CompileTimings::default(),
                |_, _| (),
            )
        })
        .unwrap_err();
    assert_eq!(parse_err.len(), 1);
    assert_eq!(parse_err[0].stage, Some(DiagnosticStage::Parsing));
    assert!(parse_err[0].message.starts_with("source-5.omg:"));
}
