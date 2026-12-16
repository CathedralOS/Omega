use super::resolve_side_table;
use symbol_resolved_trees::side_table::ResolveRefusalKind;
use syntax_trees::item::{DataMember, Item, TypeParameterKind};
use syntax_trees::statement::StatementNode;
use syntax_trees::types::TypeReferenceNode;

#[test]
fn hidden_package_arguments_belong_to_the_declaration() {
    let source = "data Pair<'a, some S, T> { state: @'a S; tag: T; } \
                  data Other<'a, some S> { state: @'a S; } \
                  data Holder<'a> { left: Pair<'a, u8>; right: Other<'a>; }";
    let program = resolve_side_table(source);
    assert!(
        program.is_ok(),
        "package data declarations should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
    let mut hidden = Vec::new();
    for name in ["Pair", "Other"] {
        let data = program
            .ast
            .root_item_handles()
            .iter()
            .find_map(|&handle| match program.ast.root_item(handle) {
                Item::Data(data) if data.name.as_str(&program.ast) == name => Some(data),
                _ => None,
            })
            .unwrap();
        let binder = &program.ast.items.type_parameters(data.type_parameters)[0];
        assert!(matches!(binder.kind, TypeParameterKind::SomeType));
        let DataMember::Field(field) = &program.ast.items.data_members(data.members)[0] else {
            panic!("missing state field");
        };
        let TypeReferenceNode::Reference { referee, .. } = program
            .ast
            .type_references
            .type_reference(field.type_reference)
        else {
            panic!("expected a borrow of hidden state");
        };
        let state_symbol = program
            .type_symbol(*referee)
            .expect("expected a declaration-scoped hidden type symbol");
        hidden.push(state_symbol);
    }
    assert_ne!(hidden[0], hidden[1]);
}

#[test]
fn package_type_arguments_include_only_public_binders() {
    let declaration = "data Package<some State, Tag> { state: @State; tag: Tag; }";
    for spelling in ["Package", "Package<u32, bool>"] {
        let source = format!("{declaration} machine take(item: {spelling}) {{}}");
        let program = resolve_side_table(&source);
        let refusal = program
            .side_table
            .refusals()
            .iter()
            .find(|error| error.kind == ResolveRefusalKind::InvalidConstructorApplication)
            .unwrap_or_else(|| {
                panic!(
                    "expected InvalidConstructorApplication for {spelling}, got {:?}",
                    program.side_table.refusals()
                )
            });
        let span = refusal.span.span;
        assert_eq!(&source[span.start..span.end], "Package");
    }
}

#[test]
fn named_openings_belong_to_the_formal_or_local_that_lends_the_value() {
    let source = "data X = u32; data Z = u16; data Packet<Tag, some S> { tag: Tag; item: @S; } \
        machine observe(a: @Packet<u8, some X>, b: @Packet<u8, some Y>) { \
            let left: @X = a.item; let right: @Y = b.item; \
            let local: @Packet<u8, some Z> = b; let value: @Z = local.item; }";
    let program = resolve_side_table(source);
    assert!(
        program.is_ok(),
        "named package openings should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
    let mut openings = Vec::new();
    for (_, type_handle) in program.dense_index.type_references.handles() {
        if let TypeReferenceNode::SomeOpening(ident) =
            program.ast.type_references.type_reference(type_handle)
        {
            let symbol = program
                .type_symbol(type_handle)
                .expect("witness opening symbol");
            openings.push((ident.as_str(&program.ast).to_owned(), symbol));
        }
    }
    assert_eq!(openings.len(), 3);
    for (local_name, opening_name) in [("left", "X"), ("right", "Y"), ("value", "Z")] {
        let local_type = program
            .dense_index
            .statements
            .handles()
            .find_map(
                |(_, stmt_handle)| match program.ast.statements.statement(stmt_handle) {
                    StatementNode::LocalData(local)
                        if local.name.as_str(&program.ast) == local_name =>
                    {
                        Some(local.type_reference)
                    }
                    _ => None,
                },
            )
            .expect("local declaration");
        let TypeReferenceNode::Reference { referee, .. } =
            program.ast.type_references.type_reference(local_type)
        else {
            panic!("expected borrow");
        };
        let witness_symbol = program.type_symbol(*referee).expect("witness type");
        let expected = openings
            .iter()
            .find(|(name, _)| name == opening_name)
            .expect("opening")
            .1;
        assert_eq!(witness_symbol, expected, "{local_name}");
    }
}

#[test]
fn opening_markers_select_hidden_slots_only() {
    for (ty, expected_span) in [
        ("Visible<some S>", "S"),
        ("Tagged<some T, u8>", "T"),
        ("Packet<some A, some B>", "Packet"),
    ] {
        let source = format!(
            "data Visible<T> {{ v: T; }} data Tagged<T, some S> {{ v: T; state: @S; }} \
            data Packet<some S> {{ state: @S; }} machine take(p: @{ty}) {{}}"
        );
        let program = resolve_side_table(&source);
        let refusal = program
            .side_table
            .refusals()
            .iter()
            .find(|error| error.kind == ResolveRefusalKind::InvalidConstructorApplication)
            .unwrap_or_else(|| {
                panic!(
                    "{ty}: expected InvalidConstructorApplication, got {:?}",
                    program.side_table.refusals()
                )
            });
        let span = refusal.span.span;
        assert_eq!(&source[span.start..span.end], expected_span);
    }
}

#[test]
fn two_visible_subjects_cannot_bind_the_same_witness_name() {
    let source = "data Packet<some S> { item: @S; } \
                  machine bad(a: @Packet<some X>, b: @Packet<some X>) {}";
    let program = resolve_side_table(source);
    let refusal = program
        .side_table
        .refusals()
        .iter()
        .find(|error| error.kind == ResolveRefusalKind::BindingNameConflict)
        .unwrap_or_else(|| {
            panic!(
                "expected BindingNameConflict, got {:?}",
                program.side_table.refusals()
            )
        });
    let span = refusal.span.span;
    assert_eq!(&source[span.start..span.end], "X");
}
