// Integration tests for `StaticMachineArgument::selected_name` and `Identifier::from_path` span retention.

use source_text::{SourceId, SourceSpan, Span};
use syntax_trees::expression::{StaticMachineArgument, StaticSymbolApplication};
use syntax_trees::{SyntaxTrees, identifier::Identifier};

#[test]
fn selected_names_retain_exact_paths_and_skip_application_arguments() {
    let mut trees = SyntaxTrees::new(SourceId(17));
    let text = source_files::SlabStr::from("Envelope::Body::Value");
    let source = trees.text.retain(text.clone());
    let member = |start, end| {
        Identifier::source_backed(source, SourceSpan::new(SourceId(17), Span::new(start, end)))
    };
    let selection = StaticMachineArgument {
        path: std::sync::Arc::from([member(0, 8), member(10, 14), member(16, 21)]),
        ..Default::default()
    };
    let exact = selection.selected_name(&trees).unwrap();
    assert!(std::ptr::eq(exact.as_str(&trees), text.as_ref()));
    assert!(
        StaticMachineArgument::default()
            .selected_name(&trees)
            .is_none()
    );

    let source = trees.text.retain(source_files::SlabStr::from(
        "Envelope::<u32>::Body::<bool8>::Value",
    ));
    let selected = |start, end, member| StaticMachineArgument {
        path: std::sync::Arc::from([Identifier::source_backed(
            source,
            SourceSpan::new(SourceId(17), Span::new(start, end)),
        )]),
        application: Some(std::sync::Arc::new(StaticSymbolApplication {
            member,
            lifetime_arguments: std::sync::Arc::from([]),
            arguments: std::sync::Arc::from([]),
        })),
        ..Default::default()
    };
    let leaf = trees
        .expressions
        .insert_static_member(selected(32, 37, Default::default()));
    let body = trees
        .expressions
        .insert_static_member(selected(17, 21, leaf));
    let joined = selected(0, 8, body).selected_name(&trees).unwrap();
    assert_eq!(joined.as_str(&trees), "Envelope::Body::Value");
    assert_eq!(
        joined.source_span(),
        SourceSpan::new(SourceId(17), Span::new(0, 37))
    );
}

#[test]
fn joining_retained_names_keeps_the_full_source_span() {
    let mut trees = SyntaxTrees::new(SourceId(17));
    let owner = trees
        .text
        .retain(source_files::SlabStr::from("outer /* gap */ inner"));
    let members = [
        Identifier::source_backed(owner, SourceSpan::new(SourceId(17), Span::new(0, 5))),
        Identifier::source_backed(owner, SourceSpan::new(SourceId(17), Span::new(16, 21))),
    ];
    let joined = Identifier::from_path(&trees, &members);
    assert_eq!(joined.as_str(&trees), "outer::inner");
    assert_eq!(
        joined.source_span(),
        SourceSpan::new(SourceId(17), Span::new(0, 21))
    );
    let single = Identifier::from_path(&trees, &members[..1]);
    assert_eq!(single.as_str(&trees), "outer");
    assert_eq!(single.source_span(), members[0].source_span());
}
