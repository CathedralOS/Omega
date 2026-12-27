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
    SourceInput(loaded).parse_batch(
        first_page,
        if independent_units {
            Layout::Independent
        } else {
            Layout::Shared
        },
        &mut CompileTimings::default(),
    )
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
fn reuse_errors_are_parsing_failures_after_fresh_errors() {
    // Only standalone units may be relocated. Give the first file a second
    // page so that reuse fails even though the new coordinates are valid.
    let mut syntax = SyntaxTrees::new_with_generation(SourceId(0), 1);
    syntax.begin_page(2);
    let retained = syntax_trees::ParsedUnit {
        syntax,
        source: source_files::SlabStr::from(""),
        root_items: Vec::new(),
        import_root_range: 0..0,
    };
    let budget = worker_budget::ExecutionBudget::with_workers(1).unwrap();
    for mut timings in [CompileTimings::default(), CompileTimings::enabled()] {
        let mut failure = |texts: &[&str]| {
            let mut units = [
                Some(ReusableUnit::Borrowed(&retained)),
                None,
                None,
                None,
                None,
                None,
            ];
            let errors = budget.run(|| {
                SourceInput(loaded(texts))
                    .parse_batch(1, Layout::Reuse(&mut units[..texts.len()]), &mut timings)
                    .unwrap_err()
            });
            assert_eq!(errors.len(), 1);
            errors.into_iter().next().unwrap()
        };
        let reuse = failure(&[""]);
        assert_eq!(reuse.stage, Some(DiagnosticStage::Parsing));
        assert_eq!(
            reuse.refusal_kind,
            Some(RefusalKind::Driver(DriverRefusalKind::ParsedSourceMismatch))
        );

        // Five fresh files share pages two at a time. A later lexical
        // failure on the first fresh page supersedes its earlier parse error.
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
    let (actual_pages, actual_sources) = SourceInput(input)
        .parse_batch(FIRST_PAGE, Layout::Shared, &mut timings)
        .unwrap();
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
fn large_batches_keep_the_last_page_and_isolate_adjacent_retained_files() {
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

    let budget = worker_budget::ExecutionBudget::with_workers(1).unwrap();
    let texts = ["data Item {}"; 30];
    let retained = SourceInput(loaded(&texts))
        .into_parsed_units(&mut CompileTimings::default())
        .unwrap();
    // Each contiguous fresh run shares one page, while each retained file owns its own page.
    for (range, page_count) in [(2..20, 20), (0..30, 30)] {
        let mut units = std::array::from_fn::<_, 30, _>(|index| {
            range
                .contains(&index)
                .then(|| ReusableUnit::Borrowed(retained[index].parsed_unit().unwrap()))
        });
        let (pages, sources) = budget.run(|| {
            SourceInput(loaded(&texts))
                .parse_batch(1, Layout::Reuse(&mut units), &mut CompileTimings::default())
                .unwrap()
        });
        let records = sources.sources.span_or_empty(sources.batch);
        assert_eq!(records.len(), texts.len());
        assert_eq!(pages.len(), page_count);
        for (index, record) in records.iter().enumerate() {
            let page = match index {
                _ if range.start == 0 => index + 1,
                0..2 => 1,
                2..20 => index,
                _ => 20,
            };
            assert_eq!(record.root_items[0].generation(), page as u32);
        }
    }
}

// One retained file used to put every fresh file of its batch on a page of
// its own, so a batch of 259 bundled files became 259 pages. Fresh files now
// share pages as an all-fresh batch would; only the retained file sits alone,
// and pages and records stay in capture order wherever it falls.
#[test]
fn retained_file_keeps_fresh_files_on_shared_pages_in_capture_order() {
    let files: Vec<LoadedSource> = (0..13)
        .map(|index| LoadedSource {
            source_id: SourceId(index),
            path: std::path::PathBuf::from(format!("File{index}.omg")).into_boxed_path(),
            source: source_files::SlabStr::from(format!("data File{index} {{}}")),
            ..Default::default()
        })
        .collect();
    let retained = SourceInput(files.iter().cloned().collect())
        .into_parsed_units(&mut CompileTimings::default())
        .unwrap();
    // Single-core parsing packs each contiguous run of fresh files onto one
    // shared page, interrupted only where a retained file owns its own page.
    let budget = worker_budget::ExecutionBudget::with_workers(1).unwrap();
    let append_fresh = |forest: &mut SourceSyntax, range: std::ops::Range<usize>| {
        budget.run(|| {
            SourceInput(files[range].iter().cloned().collect())
                .append(forest, &mut CompileTimings::default())
                .unwrap()
        });
    };
    for (retained_index, page_count, expected_pages) in [
        (0, 2, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
        (6, 3, [0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2]),
        (12, 2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
    ] {
        let mut forest = SourceSyntax::default();
        let pages_before = forest.trees.page_count();
        let batch = budget.run(|| {
            SourceInput(files.iter().cloned().collect())
                .append_reusing(&mut forest, &mut CompileTimings::default(), |file| {
                    (file.source_id.0 == retained_index).then(|| &retained[retained_index])
                })
                .unwrap()
        });
        assert_eq!(
            forest.trees.page_count() - pages_before,
            page_count,
            "retained file {retained_index}"
        );
        let records = batch.sources.span_or_empty(batch.batch);
        assert_eq!(records.len(), files.len());
        let first_page = records[0].root_items.handles[0].generation();
        for (index, record) in records.iter().enumerate() {
            assert_eq!(record.source_id, SourceId(index));
            let [root] = record.root_items.handles.as_slice() else {
                panic!("expected one root in {}", record.path.display());
            };
            assert_eq!(
                root.generation() - first_page,
                expected_pages[index],
                "page of file {index} with retained file {retained_index}"
            );
            let syntax_trees::item::Item::Data(data) = forest.trees.root_item(*root) else {
                panic!("expected data in {}", record.path.display());
            };
            assert_eq!(
                data.name.as_str(forest.trees.as_ref()),
                format!("File{index}")
            );
        }
        // Each contiguous fresh run matches the page a fresh parse of that run
        // would append, with the retained file isolated on its own page.
        let mut expected = SourceSyntax::default();
        if retained_index == 0 {
            append_fresh(&mut expected, 0..1);
            append_fresh(&mut expected, 1..13);
        } else if retained_index == 6 {
            append_fresh(&mut expected, 0..6);
            append_fresh(&mut expected, 6..7);
            append_fresh(&mut expected, 7..13);
        } else {
            append_fresh(&mut expected, 0..12);
            append_fresh(&mut expected, 12..13);
        }
        assert_eq!(forest, expected, "retained file {retained_index}");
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
    let parse_files = |ids: &[usize]| {
        let input = ids
            .iter()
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
            .collect();
        let mut syntax = SourceSyntax::default();
        SourceInput(input)
            .append(&mut syntax, &mut CompileTimings::default())
            .unwrap();
        syntax
    };
    // Reverse capture also exercises a duplicate-check word beyond the first.
    let mut ids: Vec<_> = (0..67).rev().collect();
    ids.swap(2, 3); // Include a cycle longer than a transposition.
    let mut syntax = parse_files(&ids);
    let ordered = syntax.take_selected_items(&files).unwrap();
    let expected = std::iter::once(66).chain(0..66);
    assert!(ordered.iter().map(|(id, _)| id.0).eq(expected));
    assert!(
        syntax.trees.root_item_handles().iter().copied().eq(ordered
            .iter()
            .flat_map(|(_, items)| items.handles.iter().copied()))
    );

    ids[66] = 65;
    let error = parse_files(&ids).take_selected_items(&files).unwrap_err();
    assert!(error[0].message.contains("file65.omg does not match"));
}
