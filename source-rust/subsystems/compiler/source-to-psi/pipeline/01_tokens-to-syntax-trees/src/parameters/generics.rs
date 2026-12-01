use crate::contracts::conformance::parse_conformance_trait_application;
use crate::token_input::cursor::{Input, ParseResult};
use crate::types::properties::parse_property_brackets;
use crate::types::references::parse_type_reference_handle;
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    DataProperties, MachineParameterContract, TypeParameter, TypeParameterKind,
};
use tokens::PunctuationKind;

#[derive(Default)]
pub(crate) struct ParsedGenericParameters {
    pub(crate) lifetime_parameters: Vec<Identifier>,
    pub(crate) type_parameters: HandleSpan<TypeParameter>,
    pub(crate) conformance_bounds: Vec<syntax_trees::item::GenericConformanceBound>,
}

#[derive(Clone, Copy)]
pub(crate) enum GenericParameterSyntax {
    TypeAndConst,
    StaticBinders,
    /// Proof-family `proposition` declarations, which keep `<machine F>` binders
    /// pending the separate theorem parameter migration.
    PropositionDeclaration,
    /// A structural callable signature's own binders. A proof binder such as
    /// `Inner: NonzeroIsPositive` belongs to that signature's header.
    CallableSignature,
    TraitRequirements,
    RequirementSignature,
    MachineDeclaration,
    DataDeclaration,
    MathematicalDefinition,
}

fn close_generic_parameter_list<'tokens, 'source>(
    input: Input<'tokens, 'source>,
    lifetime_parameters: Vec<Identifier>,
    type_parameters: HandleSpan<TypeParameter>,
    conformance_bounds: Vec<syntax_trees::item::GenericConformanceBound>,
) -> ParseResult<'tokens, 'source, ParsedGenericParameters> {
    let input = input.take_punctuation(PunctuationKind::Greater, ">")?;
    Ok((
        ParsedGenericParameters {
            lifetime_parameters,
            type_parameters,
            conformance_bounds,
        },
        input,
    ))
}

pub(crate) fn parse_generic_parameters<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    syntax: GenericParameterSyntax,
) -> ParseResult<'tokens, 'source, ParsedGenericParameters> {
    let allow_inferred_machine_parameters = !matches!(
        syntax,
        GenericParameterSyntax::TypeAndConst | GenericParameterSyntax::MathematicalDefinition
    );
    let allow_proposition_parameters = matches!(syntax, GenericParameterSyntax::TraitRequirements);
    let allow_value_parameters = matches!(
        syntax,
        GenericParameterSyntax::RequirementSignature
            | GenericParameterSyntax::CallableSignature
            | GenericParameterSyntax::MachineDeclaration
            | GenericParameterSyntax::MathematicalDefinition
            | GenericParameterSyntax::DataDeclaration
    );
    if !input.at_punctuation(PunctuationKind::Less) {
        return Ok((ParsedGenericParameters::default(), input));
    }

    input = input.take_punctuation(PunctuationKind::Less, "<")?;
    let mut type_parameters = arena::HandleSpan::empty();
    let mut lifetime_parameters = Vec::new();
    let conformance_bounds = Vec::new();
    let mut declared_names = Vec::<String>::new();
    let mut saw_runtime_parameter = false;

    loop {
        if input.at_punctuation(PunctuationKind::LeftBracket) {
            return Err(input.error_here(
                "property brackets attach to the name they follow: write the bounds after the type parameter, like `T [copy]`",
            ));
        }

        if input.at_punctuation(PunctuationKind::Apostrophe) {
            if saw_runtime_parameter {
                return Err(input.error_here(
                    "lifetime parameters precede type, const, and machine parameters",
                ));
            }
            let after_tick = input.take_punctuation(PunctuationKind::Apostrophe, "'")?;
            let (lifetime_name, next) = after_tick.take_identifier()?;
            if declared_names
                .iter()
                .any(|declared| declared == lifetime_name.as_str(syntax_trees))
            {
                return Err(next.error_here(format!(
                    "duplicate generic parameter `{}`",
                    lifetime_name.as_str(syntax_trees)
                )));
            }
            declared_names.push(lifetime_name.as_str(syntax_trees).to_owned());
            lifetime_parameters.push(lifetime_name);
            input = next;

            if input.at_punctuation(PunctuationKind::Comma) {
                input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                continue;
            }
            break;
        }

        let (name, mut kind, next) = if input.at_contextual_then_name("some") {
            if !matches!(syntax, GenericParameterSyntax::DataDeclaration) {
                return Err(input.error_here("a `some` type binder belongs to a data declaration"));
            }
            let input = input.take_contextual("some")?;
            let (name, input) = input.take_identifier()?;
            (name, TypeParameterKind::SomeType, input)
        } else if input.at_contextual("const") {
            let input = input.take_contextual("const")?;
            let (name, input) = input.take_identifier()?;
            let input = input.take_punctuation(PunctuationKind::Colon, ":")?;
            if input.at_keyword(tokens::KeywordKind::Machine) {
                if !allow_inferred_machine_parameters {
                    return Err(input.error_here(
                        "a static callable parameter is not admitted in this parameter list",
                    ));
                }
                let input = input.take_keyword(tokens::KeywordKind::Machine, "machine")?;
                if input.at_punctuation(PunctuationKind::LeftParen)
                    || input.at_punctuation(PunctuationKind::Less)
                {
                    return Err(
                        input.error_here(crate::types::references::INLINE_CALLABLE_TYPE_ERROR)
                    );
                }
                (
                    name,
                    TypeParameterKind::Machine {
                        contract: Some(MachineParameterContract::Inferred),
                    },
                    input,
                )
            } else {
                let (type_reference, input) = parse_type_reference_handle(syntax_trees, input)?;
                (name, TypeParameterKind::Const { type_reference }, input)
            }
        } else if input.at_keyword(tokens::KeywordKind::Machine) {
            let machine_span = input.current_source_span();
            let after_machine = input.take_keyword(tokens::KeywordKind::Machine, "machine")?;
            let (name, rest) = after_machine.take_identifier()?;
            if matches!(syntax, GenericParameterSyntax::PropositionDeclaration) {
                (name, TypeParameterKind::Machine { contract: None }, rest)
            } else {
                let rendered = name.as_str(syntax_trees);
                let message = if matches!(syntax, GenericParameterSyntax::TraitRequirements) {
                    format!(
                        "`<machine {rendered}>` is retired; write a typed static parameter instead: `const {rendered}: Callback`, `const {rendered}: Trait::member`, or `const {rendered}: |reflect|::CallableInfo`"
                    )
                } else {
                    format!(
                        "`<machine {rendered}>` is retired; write a typed static parameter instead: `const {rendered}: Callback`, `const {rendered}: Trait::member`, `const {rendered}: |reflect|::CallableInfo`, or `const {rendered}: machine`"
                    )
                };
                return Err(crate::errors::parse_error::ParseError::with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
                    message,
                    machine_span,
                ));
            }
        } else if input.at_contextual("proposition") {
            return Err(input.error_here(
                "`<proposition Relation>` is retired; declare a relation family with its \
                 mathematical type, like `<C, R: C -> C -> |proof|::Type>`",
            ));
        } else {
            let (name, input) = input.take_identifier()?;
            (name, TypeParameterKind::Type, input)
        };
        saw_runtime_parameter = true;
        input = next;
        if declared_names
            .iter()
            .any(|declared| declared == name.as_str(syntax_trees))
        {
            return Err(input.error_here(format!(
                "duplicate generic parameter `{}`",
                name.as_str(syntax_trees)
            )));
        }
        declared_names.push(name.as_str(syntax_trees).to_owned());

        if matches!(kind, TypeParameterKind::Type) && input.at_contextual("satisfies") {
            let satisfies_span = input.current_source_span();
            let rest = input.take_contextual("satisfies")?;
            let rendered_trait = parse_conformance_trait_application(syntax_trees, rest)
                .ok()
                .map(|((trait_name, _, _), _)| trait_name.as_str(syntax_trees).to_owned())
                .unwrap_or_else(|| "Trait<...>".to_owned());
            let rendered_name = name.as_str(syntax_trees);
            return Err(crate::errors::parse_error::ParseError::with_kind(
                diagnostics::ParseRefusalKind::RetiredSyntax,
                format!(
                    "`<{rendered_name} satisfies {rendered_trait}>` is retired; write a typed static parameter instead: `const {rendered_name}: {rendered_trait}`"
                ),
                satisfies_span,
            ));
        }
        if matches!(kind, TypeParameterKind::Type)
            && input.at_punctuation(PunctuationKind::Colon)
            && input
                .take_punctuation(PunctuationKind::Colon, ":")
                .and_then(|rest| rest.take_identifier().map(|(_, rest)| rest))
                .is_ok_and(|rest| rest.at_contextual("satisfies"))
        {
            return Err(input.error_here(format!(
                "a conformance has no data subject; write the evidence binder as `const {}: Trait<Data>`",
                name.as_str(syntax_trees)
            )));
        }

        // A trait's relation family `R: C -> C -> |proof|::Type` is the binder a
        // `R(left, right)` application in its requirements names; its arrow
        // domains are the family's parameters.
        if matches!(kind, TypeParameterKind::Type)
            && allow_proposition_parameters
            && input.at_punctuation(PunctuationKind::Colon)
        {
            let rest = input.take_punctuation(PunctuationKind::Colon, ":")?;
            let (family, rest) =
                crate::declarations::mathematical_bindings::parse_mathematical_type(
                    syntax_trees,
                    rest,
                )?;
            let contract = relation_family_signature(syntax_trees, &name, family)
                .map_err(|message| rest.error_here(message))?;
            kind = TypeParameterKind::Proposition {
                contract: Some(contract),
            };
            input = rest;
        }

        if matches!(kind, TypeParameterKind::Type)
            && allow_value_parameters
            && input.at_punctuation(PunctuationKind::Colon)
        {
            let rest = input.take_punctuation(PunctuationKind::Colon, ":")?;
            let (type_reference, rest) = parse_type_reference_handle(syntax_trees, rest)?;
            kind = TypeParameterKind::Value { type_reference };
            input = rest;
        }

        if matches!(kind, TypeParameterKind::Value { .. }) && input.at_contextual("satisfies") {
            let satisfies_span = input.current_source_span();
            let rendered_name = name.as_str(syntax_trees);
            return Err(crate::errors::parse_error::ParseError::with_kind(
                diagnostics::ParseRefusalKind::RetiredSyntax,
                format!(
                    "`satisfies` is retired in generic parameter lists; write `const {rendered_name}: Trait<...>` for an implementation parameter"
                ),
                satisfies_span,
            ));
        }

        if matches!(kind, TypeParameterKind::Type) && input.at_punctuation(PunctuationKind::Colon) {
            let after_colon = input.take_punctuation(PunctuationKind::Colon, ":")?;
            let parameter = name.as_str(syntax_trees);
            let bound = after_colon
                .take_identifier()
                .map(|(bound, _)| bound.as_str(syntax_trees).to_owned())
                .unwrap_or_else(|_| "copy".to_owned());
            return Err(input.error_here(format!(
                "type parameter `{parameter}` takes property bounds in brackets after its name: write `{parameter} [{bound}]`, not `{parameter}: {bound}`"
            )));
        }

        if matches!(kind, TypeParameterKind::Machine { .. })
            && input.at_punctuation(PunctuationKind::LeftBracket)
        {
            return Err(input.error_here(
                "a static callable parameter takes its contract as its type, not property brackets",
            ));
        }
        if matches!(kind, TypeParameterKind::Proposition { .. })
            && input.at_punctuation(PunctuationKind::LeftBracket)
        {
            return Err(input.error_here(
                "a relation family takes its signature as its mathematical type, not property brackets",
            ));
        }
        let bounds = if input.at_punctuation(PunctuationKind::LeftBracket) {
            let (bounds, next) = parse_property_brackets(input)?;
            input = next;
            bounds
        } else {
            DataProperties::default()
        };

        let handle = syntax_trees
            .items
            .append_type_parameter(TypeParameter { name, kind, bounds });
        type_parameters.push_contiguous(handle);

        let Some(next) = input.take_comma()? else {
            break;
        };
        input = next;
    }

    close_generic_parameter_list(
        input,
        lifetime_parameters,
        type_parameters,
        conformance_bounds,
    )
}

/// The signature of a relation family binder written as its mathematical
/// type: each arrow domain is one parameter, named by its dependent binder
/// when it has one, and the final codomain is the family's result sort,
/// which name resolution checks.
fn relation_family_signature(
    syntax_trees: &mut SyntaxTrees,
    name: &Identifier,
    family: syntax_trees::item::MathematicalTypeHandle,
) -> Result<syntax_trees::item::PropositionParameterSignature, String> {
    use syntax_trees::item::{MathematicalTypeNode, StateParameterNode};
    let family_name = name.as_str(syntax_trees).to_owned();
    let mut domains = Vec::new();
    let mut at = family;
    let result = loop {
        match syntax_trees.items.mathematical_type(at).clone() {
            MathematicalTypeNode::Arrow {
                binder,
                domain,
                codomain,
            } => {
                let MathematicalTypeNode::Ordinary(domain) =
                    syntax_trees.items.mathematical_type(domain).clone()
                else {
                    return Err(format!(
                        "relation family `{family_name}` takes ordinary types as its domains, \
                         not functions or applied families"
                    ));
                };
                domains.push((binder, domain));
                at = codomain;
            }
            MathematicalTypeNode::Ordinary(result) => break result,
            MathematicalTypeNode::Application { .. } => {
                return Err(format!(
                    "relation family `{family_name}` must end in its result sort, \
                     like `C -> C -> |proof|::Type`"
                ));
            }
        }
    };
    if domains.is_empty() {
        return Err(format!(
            "`{family_name}: ...` in a trait declares a relation family, which needs at least \
             one domain, like `{family_name}: C -> C -> |proof|::Type`"
        ));
    }
    let mut parameters = HandleSpan::empty();
    for (position, (binder, type_reference)) in domains.into_iter().enumerate() {
        let parameter_name = binder.unwrap_or_else(|| {
            Identifier::new(format!("{family_name}#{position}"), name.source_span())
        });
        let handle = syntax_trees
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: parameter_name,
                type_reference,
                is_const: false,
                is_mutable: false,
                relevance: language_core::BindingRelevance::Relevant,
            });
        let handle = syntax_trees.items.append_state_parameter_handle(handle);
        parameters.push_contiguous(handle);
    }
    Ok(syntax_trees::item::PropositionParameterSignature {
        name: name.clone(),
        parameters,
        result,
    })
}
