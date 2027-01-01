// Unit tests for generic parameter admission across declaration contexts,
// `some` openings, relation families, and retired binder spellings.

use crate::ParseError;
use crate::frontend_fixture::Lexer;
use crate::parameters::generics::{
    GenericParameterSyntax, ParsedGenericParameters, parse_generic_parameters,
};
use crate::token_input::cursor::Input;
use source_text::SourceId;
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{Item, TypeParameterKind};

const SYNTAX_CHOICES: [GenericParameterSyntax; 6] = [
    GenericParameterSyntax::DomainDeclaration,
    GenericParameterSyntax::StaticBinders,
    GenericParameterSyntax::DataDeclaration,
    GenericParameterSyntax::TraitRequirements,
    GenericParameterSyntax::RequirementSignature,
    GenericParameterSyntax::MachineDeclaration,
];

fn parse_parameters(
    source: &str,
    syntax: GenericParameterSyntax,
) -> Result<(SyntaxTrees, ParsedGenericParameters), ParseError> {
    let tokens = Lexer::new(source).tokenize().unwrap();
    let source_id = SourceId(7);
    let mut trees = SyntaxTrees::new(source_id);

    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let input = Input::new(source_id, &tokens, &structure, &mut trees);
    let (parameters, rest) = parse_generic_parameters(&mut trees, input, syntax)?;
    assert!(rest.is_empty());
    Ok((trees, parameters))
}

#[test]
fn package_openings_belong_to_a_parameter_or_local_annotation() {
    use syntax_trees::types::TypeReferenceNode;

    let parsed = crate::tests::parse_source(
        "machine read(left: @mutable Reader<some Left>, others: @mutable [Reader]) {
             let right: @mutable Reader<some Right> = @mutable others[0u64];
             let callback: Read<Left> = left.read;
         }",
    );
    let mut openings = Vec::new();
    for (_, node) in parsed.type_references.iter_type_references() {
        if let TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } = node
            && base_name.as_str(&parsed) == "Reader"
        {
            let arguments = parsed.type_references.type_reference_handles(*arguments);
            let [argument] = arguments else {
                panic!("one opened slot")
            };
            let TypeReferenceNode::SomeOpening(name) =
                parsed.type_references.type_reference(*argument)
            else {
                panic!("missing package opening");
            };
            openings.push(name.as_str(&parsed));
        }
    }
    assert_eq!(openings, ["Left", "Right"]);

    for source in [
        "data Bad { field: Reader<some S>; }",
        "machine bad() -> Reader<some S> {}",
        "machine bad(items: [Reader<some S>]) {}",
        "data Alias = Reader<some S>;",
    ] {
        let error = crate::tests::parse_error(source);
        assert!(
            error.message.contains("a parameter or local annotation"),
            "{error:?}"
        );
    }
}

#[test]
fn data_values_bind_hidden_types_in_declaration_order() {
    let trees = crate::tests::parse_source(
        "data Reader<'a, Context, some S, some T> { context: Context; first: @'a S; second: @'a T; }",
    );
    let Item::Data(data) = trees.root_items().next().unwrap() else {
        panic!("data declaration")
    };
    let parameters = trees.items.type_parameters(data.type_parameters);
    assert_eq!(data.lifetime_parameters[0].as_str(&trees), "a");
    assert_eq!(
        parameters
            .iter()
            .map(|p| p.name.as_str(&trees))
            .collect::<Vec<_>>(),
        ["Context", "S", "T"]
    );
    assert!(matches!(parameters[0].kind, TypeParameterKind::Type));
    assert!(matches!(parameters[1].kind, TypeParameterKind::SomeType));
    assert!(matches!(parameters[2].kind, TypeParameterKind::SomeType));

    for source in [
        "machine call<some S>() {}",
        "trait Read<some S> {}",
        "data Alias<some S> = u8;",
        "data Repeated<S, some S> {}",
        "data Repeated<some S, S> {}",
    ] {
        let tokens = Lexer::new(source).tokenize().unwrap();
        assert!(crate::parse_syntax_trees(&tokens).is_err(), "{source}");
    }
}

#[test]
fn inline_callable_bounds_are_rejected_and_inferred_binders_remain_admitted() {
    for syntax in SYNTAX_CHOICES {
        assert!(parse_parameters("<const Callback: machine()>", syntax).is_err());
    }
    assert!(
        parse_parameters(
            "<const Callback: machine()>",
            GenericParameterSyntax::MathematicalDefinition,
        )
        .is_err()
    );
    assert!(
        parse_parameters(
            "<const Callback: machine>",
            GenericParameterSyntax::MachineDeclaration,
        )
        .is_ok()
    );
}

#[test]
fn relation_family_binders_respect_declaration_syntax_admission() {
    for syntax in SYNTAX_CHOICES {
        let result = parse_parameters("<C, R: C -> C -> |proof|::Type>", syntax);
        let family = result.as_ref().is_ok_and(|(trees, parameters)| {
            matches!(
                trees.items.type_parameters(parameters.type_parameters)[1].kind,
                TypeParameterKind::Proposition { .. }
            )
        });
        assert_eq!(
            family,
            matches!(
                syntax,
                GenericParameterSyntax::TraitRequirements
                    | GenericParameterSyntax::DataDeclaration
                    | GenericParameterSyntax::MachineDeclaration
                    | GenericParameterSyntax::MathematicalDefinition
            )
        );
        assert!(parse_parameters("<proposition Relation>", syntax).is_err());
    }
}

#[test]
fn conformance_and_value_binders_keep_distinct_admission() {
    for syntax in SYNTAX_CHOICES {
        let conformance = parse_parameters("<Evidence satisfies Trait<Value>>", syntax)
            .err()
            .expect("retired satisfies binder must reject");
        assert_eq!(
            conformance.kind,
            diagnostics::ParseRefusalKind::RetiredSyntax
        );
        assert!(
            conformance.message.contains("const Evidence: Trait"),
            "diagnostic must print the replacement: {}",
            conformance.message
        );
        assert!(parse_parameters("<Evidence: Value satisfies Trait>", syntax).is_err());
        let value = parse_parameters("<Count: usize>", syntax);
        assert_eq!(
            value.is_ok(),
            matches!(
                syntax,
                GenericParameterSyntax::DomainDeclaration
                    | GenericParameterSyntax::DataDeclaration
                    | GenericParameterSyntax::RequirementSignature
                    | GenericParameterSyntax::MachineDeclaration
            )
        );
        if let Ok((trees, parameters)) = value {
            assert!(matches!(
                trees.items.type_parameters(parameters.type_parameters)[0].kind,
                TypeParameterKind::Value { .. }
            ));
        }
    }
}

#[test]
fn retired_static_parameter_spellings_report_replacements() {
    for syntax in SYNTAX_CHOICES {
        let error = parse_parameters("<machine Selected>", syntax)
            .err()
            .expect("retired <machine Selected> binder must reject");
        assert_eq!(error.kind, diagnostics::ParseRefusalKind::RetiredSyntax);
        assert!(
            error.message.contains("const Selected: Callback")
                && error.message.contains("const Selected: Trait::member")
                && error
                    .message
                    .contains("const Selected: |reflect|::CallableInfo"),
            "diagnostic must print replacements: {}",
            error.message
        );
    }

    for (source, expected) in [
        (
            "machine apply<const F: machine>(x: u32) -> u32 requires machine F(x: u32) -> u32; { F(x) }",
            "const F: Callback",
        ),
        (
            "machine apply<const F: machine>(x: u32) -> u32 requires machine F satisfies Trait::step; { F(x) }",
            "const F: Trait::requirement",
        ),
        (
            "machine clear(item: @mutable u32) satisfies A::clear, B::clear { $item = 0; }",
            "at most one requirement",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        assert_eq!(error.kind, diagnostics::ParseRefusalKind::RetiredSyntax);
        assert!(
            error.message.contains(expected),
            "expected `{expected}` in: {}",
            error.message
        );
    }
}

#[test]
fn typed_static_parameters_parse_across_declarations() {
    for syntax in [
        GenericParameterSyntax::MachineDeclaration,
        GenericParameterSyntax::DataDeclaration,
        GenericParameterSyntax::TraitRequirements,
    ] {
        let (trees, parameters) = parse_parameters(
            "<'held, Value, const Selected: Buffered<'held, Value, 3u64>>",
            syntax,
        )
        .unwrap();
        assert_eq!(parameters.lifetime_parameters.len(), 1);
        let params = trees.items.type_parameters(parameters.type_parameters);
        assert_eq!(params.len(), 2);
        assert_eq!(params[1].name.as_str(&trees), "Selected");
        assert!(matches!(params[1].kind, TypeParameterKind::Const { .. }));
    }
}
