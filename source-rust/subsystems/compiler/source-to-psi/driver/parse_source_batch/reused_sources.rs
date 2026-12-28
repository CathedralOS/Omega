// Discovery summaries survive scratch reset and retain the identities of a fresh parse.

use super::*;
use crate::CompileTimings;
use source_text::SourceId;
use std::path::PathBuf;
use std::sync::Arc;

fn core_sources() -> Vec<(PathBuf, source_files::SlabStr)> {
    fn collect(dir: &std::path::Path, paths: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(dir).expect("bundled core is readable") {
            let path = entry.expect("core entry").path();
            if path.is_dir() {
                collect(&path, paths);
            } else if path.extension().is_some_and(|extension| extension == "omg") {
                paths.push(path);
            }
        }
    }
    let core = crate::test_support::fixture_repository::root().join("source/library/core");
    let mut paths = Vec::new();
    collect(&core, &mut paths);
    paths.sort();
    paths
        .into_iter()
        .map(|path| {
            let text = std::fs::read_to_string(&path).expect("core source is UTF-8");
            (path, source_files::SlabStr::from(text))
        })
        .collect()
}

fn loaded(
    source_id: usize,
    path: &std::path::Path,
    source: &source_files::SlabStr,
) -> LoadedSource {
    LoadedSource {
        source_id: SourceId(source_id),
        path: Box::from(path),
        source: source.clone(),
        ..Default::default()
    }
}

#[test]
fn compilation_parses_identical_bytes_once_and_replaces_changed_source() {
    let path = PathBuf::from("unit.omg");
    let first = source_files::SlabStr::from("machine first() {}");
    let next = source_files::SlabStr::from("machine next() {}");
    let mut compilation = CompilationSources::default();
    let mut parse = |file| {
        compilation
            .parsed_units(&[file], &mut Default::default())
            .unwrap()
            .pop()
            .unwrap()
    };
    let original = parse(loaded(2, &path, &first));
    let mut other = loaded(17, &path, &first);
    other.scope = source_provenance::DependencyScope::Build;
    assert!(Arc::ptr_eq(&original, &parse(other)));
    let replacement = parse(loaded(2, &path, &next));
    assert_eq!(replacement.free_machines("next").count(), 1);
    assert_eq!(original.free_machines("first").count(), 1);
}

// Discovery parses every unit under private coordinates; admission
// gives each file a different source ID and a later page. The adopted
// parse must be exactly the forest and roots a fresh parse of the
// same bytes would have produced there, for every core construct.
#[test]
fn adopted_discovery_parse_equals_a_fresh_parse_at_admitted_coordinates() {
    let sources = core_sources();
    assert!(sources.len() > 20, "core sources were found");
    let units = SourceInput(
        sources
            .iter()
            .enumerate()
            .map(|(index, (path, text))| loaded(usize::MAX - index, path, text))
            .collect(),
    )
    .into_parsed_units(&mut CompileTimings::default())
    .expect("core parses");
    let prefix = source_files::SlabStr::from("data Prefix {}");
    let mut fresh = SourceSyntax::default();
    let mut adopted = SourceSyntax::default();
    for forest in [&mut fresh, &mut adopted] {
        SourceInput(
            [loaded(500, std::path::Path::new("prefix.omg"), &prefix)]
                .into_iter()
                .collect(),
        )
        .append(forest, &mut CompileTimings::default())
        .unwrap();
    }
    for (index, (path, text)) in sources.iter().enumerate().rev() {
        let admitted =
            || -> LoadedSources { [loaded(1000 + index, path, text)].into_iter().collect() };
        let expected = SourceInput(admitted())
            .append(&mut fresh, &mut CompileTimings::default())
            .unwrap();
        let actual = SourceInput(admitted())
            .append_reusing_arcs(
                &mut adopted,
                &mut CompileTimings::default(),
                vec![Some(Arc::new(units[index].clone()))],
            )
            .unwrap();
        let mut summaries = actual.sources.span_or_empty(actual.batch).to_vec();
        assert!(summaries[0].root_items.handles.is_empty());
        let mut admitted = adopted
            .materialize_all_deferred(&mut CompileTimings::default())
            .unwrap();
        assert_eq!(admitted.len(), 1);
        assert_eq!(admitted[0].0, SourceId(1000 + index));
        summaries[0].root_items.handles = std::mem::take(&mut admitted[0].1);
        assert_eq!(
            summaries,
            expected.sources.span_or_empty(expected.batch),
            "{}",
            path.display()
        );
        if path.ends_with("memory/region.omg") {
            // Equality alone would miss both paths dropping mathematical roots.
            for forest in [fresh.trees.as_ref(), adopted.trees.as_ref()] {
                let handle = forest
                    .root_mathematical_definition_handles()
                    .iter()
                    .copied()
                    .find(|handle| {
                        forest
                            .root_mathematical_definition(*handle)
                            .name
                            .as_str(forest)
                            == "no_wrap"
                    })
                    .expect("the admitted region predicate remains a root");
                let definition = forest.root_mathematical_definition(handle);
                assert_eq!(
                    definition.name.source_span().source_id,
                    SourceId(1000 + index)
                );
                assert_eq!(
                    handle.generation(),
                    expected.sources.span_or_empty(expected.batch)[0]
                        .root_items
                        .handles[0]
                        .generation()
                );
            }
        }
    }
    assert_eq!(adopted, fresh);
    assert_eq!(adopted.trees.page_count(), fresh.trees.page_count());
}

// A retained parse of different bytes is never adopted: the file
// parses afresh, so a changed capture cannot reuse stale syntax.
#[test]
fn retained_parse_of_other_bytes_is_not_adopted() {
    let path = std::path::Path::new("unit.omg");
    let old = source_files::SlabStr::from("data Old { value: u8 }");
    let new = source_files::SlabStr::from("data New { value: u8 }");
    assert_eq!(old.len(), new.len());
    let units = SourceInput([loaded(usize::MAX, path, &old)].into_iter().collect())
        .into_parsed_units(&mut CompileTimings::default())
        .unwrap();
    let mut fresh = SourceSyntax::default();
    let mut reused = SourceSyntax::default();
    let expected = SourceInput([loaded(3, path, &new)].into_iter().collect())
        .append(&mut fresh, &mut CompileTimings::default())
        .unwrap();
    let actual = SourceInput([loaded(3, path, &new)].into_iter().collect())
        .append_reusing_arcs(
            &mut reused,
            &mut CompileTimings::default(),
            vec![Some(Arc::new(units[0].clone()))],
        )
        .unwrap();
    let header = reused.deferred[0]
        .unit
        .declarations(SourceId(3))
        .next()
        .unwrap();
    assert_eq!(header.name, "New");
    let mut summaries = actual.sources.span_or_empty(actual.batch).to_vec();
    let mut admitted = reused
        .materialize_all_deferred(&mut CompileTimings::default())
        .unwrap();
    summaries[0].root_items.handles = std::mem::take(&mut admitted[0].1);
    assert_eq!(summaries, expected.sources.span_or_empty(expected.batch));
    assert_eq!(reused, fresh);
}

#[test]
fn mixed_reuse_places_the_roots_and_source_records_in_capture_order() {
    let files: Vec<_> = ["Alpha", "Beta", "Gamma", "Delta"]
        .into_iter()
        .enumerate()
        .map(|(index, name)| {
            loaded(
                index,
                std::path::Path::new(name),
                &source_files::SlabStr::from(format!("data {name} {{}}")),
            )
        })
        .collect();
    let retained = SourceInput(files.iter().cloned().rev().collect())
        .into_parsed_units(&mut CompileTimings::default())
        .unwrap();
    for bits in [1, 2, 5, 10, 15] {
        let mut expected = SourceSyntax::default();
        let mut expected_records = Vec::new();
        for file in &files {
            let parsed = SourceInput([file.clone()].into_iter().collect())
                .append(&mut expected, &mut CompileTimings::default())
                .unwrap();
            expected_records.extend_from_slice(parsed.sources.span_or_empty(parsed.batch));
        }
        let mut actual = SourceSyntax::default();
        let offered = (0..files.len())
            .map(|index| {
                (bits & (1 << index) != 0)
                    .then(|| Arc::new(retained[files.len() - 1 - index].clone()))
            })
            .collect();
        let records = SourceInput(files.iter().cloned().collect())
            .append_reusing_arcs(&mut actual, &mut CompileTimings::default(), offered)
            .unwrap();
        assert_eq!(actual.trees.syntax_node_count(), 0);
        let bytes = record_storage::encode(&actual, Default::default()).unwrap();
        let decoded: SourceSyntax = record_storage::decode(&bytes, Default::default()).unwrap();
        assert_eq!(decoded, actual);
        actual = decoded;
        let mut summaries = records.sources.span_or_empty(records.batch).to_vec();
        let admitted = actual
            .materialize_all_deferred(&mut CompileTimings::default())
            .unwrap();
        assert_eq!(admitted.len(), summaries.len());
        for (summary, (source_id, handles)) in summaries.iter_mut().zip(admitted) {
            assert_eq!(summary.source_id, source_id);
            summary.root_items.handles = handles;
        }
        assert_eq!(summaries, expected_records, "mask {bits}");
        assert_eq!(actual, expected, "mask {bits}");
    }
}

#[test]
fn failed_discovery_does_not_append_headers_or_pages() {
    let captured = loaded(
        2,
        std::path::Path::new("known.omg"),
        &source_files::SlabStr::from("data Known {}"),
    );
    let invalid = loaded(
        3,
        std::path::Path::new("bad.omg"),
        &source_files::SlabStr::from("machine"),
    );
    let retained = SourceInput([captured.clone()].into_iter().collect())
        .into_parsed_units(&mut CompileTimings::default())
        .unwrap()
        .pop()
        .unwrap();
    let mut forest = SourceSyntax::default();
    let before = forest.clone();
    let errors = SourceInput([captured, invalid].into_iter().collect())
        .append_reusing_arcs(
            &mut forest,
            &mut CompileTimings::default(),
            vec![Some(Arc::new(retained)), None],
        )
        .unwrap_err();
    assert_eq!(errors[0].stage, Some(diagnostics::DiagnosticStage::Parsing));
    assert_eq!(forest, before);
}

#[test]
fn deferred_checkpoint_rejects_stale_build_summary() {
    let source = loaded(
        1,
        std::path::Path::new("build.omg"),
        &source_files::SlabStr::from("machine build() {}"),
    );
    let mut syntax = SourceSyntax::default();
    SourceInput([source].into_iter().collect())
        .append_reusing_arcs(&mut syntax, &mut CompileTimings::default(), vec![None])
        .unwrap();
    let mut bytes = record_storage::encode(&syntax, Default::default()).unwrap();
    let restored: SourceSyntax = record_storage::decode(&bytes, Default::default()).unwrap();
    assert_eq!(restored, syntax);
    let entry = bytes
        .windows(b"machine build()".len())
        .position(|window| window == b"machine build()")
        .unwrap();
    bytes[entry + b"machine ".len()] = b'w';
    assert!(record_storage::decode::<SourceSyntax>(&bytes, Default::default()).is_err());
}
