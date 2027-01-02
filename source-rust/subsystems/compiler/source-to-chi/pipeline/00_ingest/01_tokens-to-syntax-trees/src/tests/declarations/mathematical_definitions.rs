// Tests top-level `let` and `boundary let` mathematical definitions, universe/type binder telescopes, right-associative arrow types, and chained type applications.

use crate::frontend_fixture::Lexer;
use crate::parse_syntax_trees;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::item::{
    MathematicalDefinitionBody, MathematicalTypeHandle, MathematicalTypeNode, TypeParameterKind,
};
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::types::TypeReferenceNode;

fn parse(source: &str) -> SyntaxTrees {
    let tokens = Lexer::new(source).tokenize().expect("tokenize");
    parse_syntax_trees(&tokens).expect("parse")
}

fn single_definition(parsed: &SyntaxTrees) -> &syntax_trees::item::MathematicalDefinition {
    let handles = parsed.root_mathematical_definition_handles();
    assert_eq!(handles.len(), 1, "exactly one mathematical definition");
    parsed.root_mathematical_definition(handles[0])
}

fn render_type(parsed: &SyntaxTrees, handle: MathematicalTypeHandle) -> String {
    match parsed.items.mathematical_type(handle) {
        MathematicalTypeNode::Ordinary(reference) => render_type_reference(parsed, *reference),
        MathematicalTypeNode::Arrow {
            binder,
            domain,
            codomain,
        } => {
            let domain = render_type(parsed, *domain);
            let codomain = render_type(parsed, *codomain);
            match binder {
                Some(binder) => format!("({}: {domain}) -> {codomain}", binder.as_str(parsed)),
                None => format!("{domain} -> {codomain}"),
            }
        }
        MathematicalTypeNode::Application { callee, arguments } => {
            let callee = render_type(parsed, *callee);
            let arguments = parsed
                .expressions
                .expression_handles(*arguments)
                .iter()
                .map(|argument| render_expression(parsed, *argument))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{callee}({arguments})")
        }
    }
}

fn render_expression(parsed: &SyntaxTrees, handle: ExpressionHandle) -> String {
    match parsed.expressions.expression(handle) {
        ExpressionNode::Name {
            members: path,
            application: None,
        } => parsed
            .expressions
            .identifier_path_members(path.to_owned())
            .iter()
            .map(|member| member.as_str(parsed))
            .collect::<Vec<_>>()
            .join("::"),
        other @ ExpressionNode::Match(_)
        | other @ ExpressionNode::Block(_)
        | other @ ExpressionNode::SavedSubject(_)
        | other @ ExpressionNode::ArrayLiteral(_)
        | other @ ExpressionNode::Atomic(_)
        | other @ ExpressionNode::Binary(_)
        | other @ ExpressionNode::Boolean(_)
        | other @ ExpressionNode::Cast(_)
        | other @ ExpressionNode::Call(_)
        | other @ ExpressionNode::Float(_)
        | other @ ExpressionNode::UndeterminedNaN(_)
        | other @ ExpressionNode::Indexed(_)
        | other @ ExpressionNode::Integer(_)
        | other @ ExpressionNode::Membership(_)
        | other @ ExpressionNode::Member(_)
        | other @ ExpressionNode::Borrow(_)
        | other @ ExpressionNode::Name { .. }
        | other @ ExpressionNode::Range(_)
        | other @ ExpressionNode::RequirementBinding(_)
        | other @ ExpressionNode::StructLiteral(_)
        | other @ ExpressionNode::String(_)
        | other @ ExpressionNode::Unary(_)
        | other @ ExpressionNode::TypeExpression(_)
        | other @ ExpressionNode::ZeroValue(_) => {
            panic!("unexpected expression in test: {other:?}")
        }
    }
}

fn render_type_reference(parsed: &SyntaxTrees, handle: TypeReferenceHandle) -> String {
    match parsed.type_references.type_reference(handle) {
        TypeReferenceNode::Named(name) => name.as_str(parsed).to_owned(),
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            let arguments = parsed
                .type_references
                .type_reference_handles(*arguments)
                .iter()
                .map(|argument| render_type_reference(parsed, *argument))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{}<{arguments}>", base_name.as_str(parsed))
        }
        TypeReferenceNode::Unit => "()".to_owned(),
        TypeReferenceNode::ConstExpression(expression) => {
            match parsed.expressions.expression(*expression) {
                ExpressionNode::Integer(literal) => literal.to_string(),
                other @ ExpressionNode::Match(_)
                | other @ ExpressionNode::Block(_)
                | other @ ExpressionNode::SavedSubject(_)
                | other @ ExpressionNode::ArrayLiteral(_)
                | other @ ExpressionNode::Atomic(_)
                | other @ ExpressionNode::Binary(_)
                | other @ ExpressionNode::Boolean(_)
                | other @ ExpressionNode::Cast(_)
                | other @ ExpressionNode::Call(_)
                | other @ ExpressionNode::Float(_)
                | other @ ExpressionNode::UndeterminedNaN(_)
                | other @ ExpressionNode::Indexed(_)
                | other @ ExpressionNode::Membership(_)
                | other @ ExpressionNode::Member(_)
                | other @ ExpressionNode::Borrow(_)
                | other @ ExpressionNode::Name { .. }
                | other @ ExpressionNode::Range(_)
                | other @ ExpressionNode::RequirementBinding(_)
                | other @ ExpressionNode::StructLiteral(_)
                | other @ ExpressionNode::String(_)
                | other @ ExpressionNode::Unary(_)
                | other @ ExpressionNode::TypeExpression(_)
                | other @ ExpressionNode::ZeroValue(_) => {
                    panic!("unexpected static argument in test: {other:?}")
                }
            }
        }
        other @ TypeReferenceNode::Reference { .. }
        | other @ TypeReferenceNode::Constrained { .. }
        | other @ TypeReferenceNode::FixedArray { .. }
        | other @ TypeReferenceNode::Slice { .. }
        | other @ TypeReferenceNode::StaticSelection(_)
        | other @ TypeReferenceNode::ConstructorCarrier(_)
        | other @ TypeReferenceNode::Callable { .. }
        | other @ TypeReferenceNode::SomeOpening(_) => {
            panic!("unexpected type reference in test: {other:?}")
        }
    }
}

#[test]
fn parses_mathematical_let_with_relevant_and_erased_parameters() {
    let parsed = parse(
        "let greater_than(limit: i32, value [erased]: i32): core::Strict<0> =\n    value > limit;",
    );
    assert_eq!(parsed.root_item_handles().len(), 0);
    let definition = single_definition(&parsed);
    assert_eq!(definition.name.as_str(&parsed), "greater_than");
    assert!(!definition.is_public);
    assert!(definition.type_parameters.is_empty());

    let parameters = parsed.items.mathematical_parameters(definition.parameters);
    assert_eq!(parameters.len(), 2);
    let limit = parsed.items.mathematical_parameter(parameters[0]);
    assert_eq!(limit.name.as_str(&parsed), "limit");
    assert_eq!(limit.relevance, language_core::BindingRelevance::Relevant);
    assert_eq!(render_type(&parsed, limit.ty), "i32");
    let value = parsed.items.mathematical_parameter(parameters[1]);
    assert_eq!(value.name.as_str(&parsed), "value");
    assert_eq!(value.relevance, language_core::BindingRelevance::Erased);

    assert_eq!(render_type(&parsed, definition.result), "core::Strict<0>");
    assert!(matches!(
        definition.body,
        MathematicalDefinitionBody::Definition(_)
    ));
}

#[test]
fn parses_universe_and_type_binder_telescope() {
    let parsed = parse(
        "let compose<u: core::Level, v: core::Level, w: core::Level,
             A: core::Type<u>, B: core::Type<v>, C: core::Type<w>>(
    f: B -> C, g: A -> B, value: A
): C = f(g(value));",
    );
    let definition = single_definition(&parsed);
    assert_eq!(definition.name.as_str(&parsed), "compose");

    let binders = parsed.items.type_parameters(definition.type_parameters);
    assert_eq!(binders.len(), 6);
    assert_eq!(binders[0].name.as_str(&parsed), "u");
    assert!(matches!(binders[0].kind, TypeParameterKind::Value { .. }));
    let TypeParameterKind::Value { type_reference } = &binders[3].kind else {
        panic!("`A: core::Type<u>` parses as a value binder");
    };
    assert_eq!(
        render_type_reference(&parsed, *type_reference),
        "core::Type<u>"
    );

    let parameters = parsed.items.mathematical_parameters(definition.parameters);
    assert_eq!(parameters.len(), 3);
    let first_parameter = parsed.items.mathematical_parameter(parameters[0]);
    assert_eq!(first_parameter.name.as_str(&parsed), "f");
    assert_eq!(render_type(&parsed, first_parameter.ty), "B -> C");
    let second_parameter = parsed.items.mathematical_parameter(parameters[1]);
    assert_eq!(render_type(&parsed, second_parameter.ty), "A -> B");
    assert_eq!(render_type(&parsed, definition.result), "C");
}

#[test]
fn parses_boundary_let_as_bodyless_assumption() {
    let parsed = parse(
        "boundary let choose<u: core::Level, A: core::Type<u>>(
    inhabited: core::Squash<A>
): A;",
    );
    let definition = single_definition(&parsed);
    assert_eq!(definition.name.as_str(&parsed), "choose");
    assert_eq!(render_type(&parsed, definition.result), "A");
    assert_eq!(definition.body, MathematicalDefinitionBody::Assumption);

    let parameters = parsed.items.mathematical_parameters(definition.parameters);
    assert_eq!(parameters.len(), 1);
    let inhabited = parsed.items.mathematical_parameter(parameters[0]);
    assert_eq!(render_type(&parsed, inhabited.ty), "core::Squash<A>");
}

#[test]
fn arrow_types_associate_right_and_bind_domains() {
    let parsed = parse("let fam(u: core::Level): A -> B -> C =\n    term;");
    let definition = single_definition(&parsed);
    assert_eq!(render_type(&parsed, definition.result), "A -> B -> C");

    let parsed = parse("let dependent(u: core::Level): (value: A) -> F(value) =\n    term;");
    let definition = single_definition(&parsed);
    assert_eq!(
        render_type(&parsed, definition.result),
        "(value: A) -> F(value)"
    );

    let parsed = parse("let higher(u: core::Level): (A -> B) -> C =\n    term;");
    let definition = single_definition(&parsed);
    assert_eq!(render_type(&parsed, definition.result), "A -> B -> C");
    assert!(matches!(
        parsed.items.mathematical_type(definition.result),
        MathematicalTypeNode::Arrow { domain, .. }
            if matches!(
                parsed.items.mathematical_type(*domain),
                MathematicalTypeNode::Arrow { .. }
            )
    ));
}

#[test]
fn chained_type_applications_share_the_expression_page_with_nested_calls() {
    let source = "boundary let project(): Family(lower, distance(start, end))()(upper);";
    let parsed = parse(source);
    let mut result = single_definition(&parsed).result;
    for (start, expected) in [
        (5, &["upper"][..]),
        (0, &[][..]),
        (3, &["lower", "distance(start, end)"][..]),
    ] {
        let MathematicalTypeNode::Application { callee, arguments } =
            parsed.items.mathematical_type(result)
        else {
            panic!("expected an application suffix");
        };
        assert_eq!(arguments.start().arena_index(), start);
        let generation = if expected.is_empty() {
            0
        } else {
            callee.generation()
        };
        assert_eq!(arguments.start().generation(), generation);
        let members = parsed.expressions.expression_handles(*arguments);
        assert_eq!(members.len(), expected.len());
        for (handle, spelling) in members.iter().zip(expected) {
            let span = parsed.expressions.source_span(*handle).span;
            assert_eq!(&source[span.start..span.end], *spelling);
        }
        result = *callee;
    }
    assert_eq!(render_type(&parsed, result), "Family");
}

#[test]
fn type_applications_require_an_argument_after_a_comma() {
    for source in [
        "boundary let project(): Family(lower,);",
        "boundary let project(): Family()(lower,,upper);",
    ] {
        let error = crate::tests::parse_error(source);
        assert_eq!(error.source_span.span.start, source.find(',').unwrap() + 1);
    }
}

#[test]
fn empty_parameter_list_names_a_nullary_definition() {
    let parsed = parse("let pi(): core::Real = term;");
    let definition = single_definition(&parsed);
    assert_eq!(definition.name.as_str(&parsed), "pi");
    assert!(definition.parameters.is_empty());
    assert_eq!(render_type(&parsed, definition.result), "core::Real");
}

#[test]
fn top_level_let_requires_a_body_or_boundary() {
    let error = crate::tests::parse_error("let f(): A;");
    crate::tests::expect_error(&error, "boundary let");
}

#[test]
fn boundary_let_rejects_a_body() {
    let error = crate::tests::parse_error("boundary let f(): A = term;");
    crate::tests::expect_error(&error, "`;`");
}

#[test]
fn let_declaration_rejects_lifetime_and_machine_binders() {
    let error = crate::tests::parse_error("let f<'a>(): A = term;");
    assert!(error.message.contains("lifetime"), "{}", error.message);

    let error = crate::tests::parse_error("let f<machine M>(): A = term;");
    assert!(error.message.contains("machine"), "{}", error.message);
}

#[test]
fn dependent_binder_requires_an_arrow() {
    let error = crate::tests::parse_error("let f(): (value: A) = term;");
    assert!(error.message.contains("->"), "{}", error.message);
}

#[test]
fn mathematical_roots_and_their_bodies_are_retained_on_syntax_trees() {
    let empty = parse("");
    let definition = parse("let pi(): core::Real = term;");
    let other_body = parse("let pi(): core::Real = zero;");
    assert!(empty.root_mathematical_definition_handles().is_empty());
    assert!(definition.root_item_handles().is_empty());
    let handle = definition.root_mathematical_definition_handles()[0];
    assert_eq!(
        definition
            .root_mathematical_definition(handle)
            .name
            .as_str(&definition),
        "pi"
    );
    assert_ne!(definition, other_body);
}

#[test]
fn mathematical_identity_static_selection_parses_in_type_positions() {
    let parsed = parse(
        "let symmetry<u: |proof|::Level, T: |proof|::Type<u>>(start: T, end: T, equality: |proof|::Identity::<T>(start, end)): |proof|::Identity::<T>(end, start) = equality;",
    );
    let definition = single_definition(&parsed);
    let parameters = parsed.items.mathematical_parameters(definition.parameters);
    assert_eq!(parameters.len(), 3);
    for ty_handle in [
        parsed.items.mathematical_parameter(parameters[2]).ty,
        definition.result,
    ] {
        let MathematicalTypeNode::Application { callee, arguments } =
            parsed.items.mathematical_type(ty_handle)
        else {
            panic!("expected Identity type application");
        };
        assert_eq!(parsed.expressions.expression_handles(*arguments).len(), 2);
        let MathematicalTypeNode::Ordinary(reference) = parsed.items.mathematical_type(*callee)
        else {
            panic!("expected ordinary callee for Identity");
        };
        assert!(matches!(
            parsed.type_references.type_reference(*reference),
            TypeReferenceNode::StaticSelection(_)
        ));
    }
}

#[test]
fn parses_transparent_machine_equations_with_clauses_and_dependent_types() {
    let parsed = parse(
        r#"
        public machine square(value: u8) -> u16
            ensures result <= 65025u16
            reaches none
        = (value as u16) * (value as u16);

        machine get(bytes: @[u8], index: u64) -> u8
            requires index < bytes.length
        = bytes[index];

        machine pi() -> core::Real = term;

        machine compose<
            u: |proof|::Level,
            v: |proof|::Level,
            w: |proof|::Level,
            A: |proof|::Type<u>,
            B: |proof|::Type<v>,
            C: |proof|::Type<w>
        >(outer: B -> C, inner: A -> B, value: A) -> C = outer(inner(value));

        machine symmetry<u: |proof|::Level, T: |proof|::Type<u>>(
            start: T, end: T, equality: |proof|::Identity::<T>(start, end)
        ) -> |proof|::Identity::<T>(end, start) = equality;

        machine countdown(n: u64) -> u64
            terminates by n
        = match n == 0u64 {
            true -> 0u64,
            false -> countdown(n - 1u64),
        };

        boundary machine family_axiom<A: |proof|::Type<0>, F: A -> |proof|::Type<0>>(
            x: A
        ) -> F(x);
        "#,
    );
    let handles = parsed.root_mathematical_definition_handles();
    assert_eq!(handles.len(), 7);
    assert!(parsed.root_item_handles().is_empty());

    let square = parsed.root_mathematical_definition(handles[0]);
    assert!(square.is_public);
    assert_eq!(square.name.as_str(&parsed), "square");
    assert!(square.declares_reaches_none);
    assert_eq!(parsed.items.capability_contracts(square.contracts).len(), 1);
    assert!(matches!(
        square.body,
        MathematicalDefinitionBody::Definition(_)
    ));

    let get = parsed.root_mathematical_definition(handles[1]);
    assert!(!get.is_public);
    assert_eq!(get.name.as_str(&parsed), "get");
    assert_eq!(parsed.items.capability_contracts(get.contracts).len(), 1);

    let pi = parsed.root_mathematical_definition(handles[2]);
    assert!(pi.parameters.is_empty());
    assert_eq!(render_type(&parsed, pi.result), "core::Real");

    let compose = parsed.root_mathematical_definition(handles[3]);
    assert_eq!(
        parsed.items.type_parameters(compose.type_parameters).len(),
        6
    );
    assert_eq!(
        parsed
            .items
            .mathematical_parameters(compose.parameters)
            .len(),
        3
    );

    let countdown = parsed.root_mathematical_definition(handles[5]);
    assert!(!countdown.ranking_subjects.is_empty());

    let axiom = parsed.root_mathematical_definition(handles[6]);
    assert_eq!(axiom.name.as_str(&parsed), "family_axiom");
    assert!(matches!(axiom.body, MathematicalDefinitionBody::Assumption));
}

#[test]
fn rejects_invalid_transparent_machine_equations_and_parameterized_const() {
    for (source, expected) in [
        ("boundary machine f(x: u8) -> u8 = x;", "boundary machine"),
        ("machine f(x: u8) = x;", "result type"),
        ("machine f -> u8 = 1u8;", "parameter list"),
        ("machine f(x: @mutable u8) -> u8 = 0u8;", "@mutable"),
        ("machine f(x: u8) -> u8 reaches IO = x;", "empty reach"),
        ("machine f(x: u8) -> u8 terminates? = x;", "terminates?"),
        ("machine f(x: u8) -> u8 blocks? = x;", "blocks"),
        ("machine f(x: u8) -> u8 suspends? = x;", "suspends"),
        ("machine f(x: u8) -> u8 crashes? Trap = x;", "crashes"),
        ("machine f(x: u8) -> u8 stack 32 bytes = x;", "stack"),
        (
            "machine f(x: u8) -> u8 requires x > 0u8, = x;",
            "proof fact",
        ),
        ("machine f(x: u8) -> u8 requires; = x;", ""),
        ("machine f(x: u8) -> u8 requires x > 0u8; = x;", ""),
        (
            "machine outer() { machine inner(x: u8) -> u8 = x; }",
            "nested",
        ),
        ("const f(x: u8) -> u8 = x;", ""),
    ] {
        let error = crate::tests::parse_error(source);
        if !expected.is_empty() {
            assert!(
                error.message.contains(expected),
                "expected `{expected}` for `{source}`, got: {}",
                error.message
            );
        }
    }
}
