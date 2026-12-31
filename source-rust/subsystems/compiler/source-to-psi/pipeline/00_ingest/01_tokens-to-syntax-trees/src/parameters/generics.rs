// Parses `<...>` generic parameter lists across declaration contexts, enforcing
// lifetime-first ordering and context-specific binder rules.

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
    pub(crate) lifetime_parameters: Vec<Identifier>, // Always precede type/const/value parameters.
    pub(crate) type_parameters: HandleSpan<TypeParameter>,
}

#[derive(Clone, Copy)]
pub(crate) enum GenericParameterSyntax {
    DomainDeclaration,
    StaticBinders,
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
) -> ParseResult<'tokens, 'source, ParsedGenericParameters> {
    let input = input.take_punctuation(PunctuationKind::Greater, ">")?;
    Ok((
        ParsedGenericParameters {
            lifetime_parameters,
            type_parameters,
        },
        input,
    ))
}

pub(crate) fn parse_generic_parameters<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    syntax: GenericParameterSyntax,
) -> ParseResult<'tokens, 'source, ParsedGenericParameters> {
    if !input.at_punctuation(PunctuationKind::Less) {
        return Ok((ParsedGenericParameters::default(), input));
    }
    let allow_inferred_machine_parameters = !matches!(
        syntax,
        GenericParameterSyntax::DomainDeclaration | GenericParameterSyntax::MathematicalDefinition
    );
    let allow_proposition_parameters = matches!(syntax, GenericParameterSyntax::TraitRequirements);
    let allow_value_parameters = matches!(
        syntax,
        GenericParameterSyntax::DomainDeclaration
            | GenericParameterSyntax::RequirementSignature
            | GenericParameterSyntax::CallableSignature
            | GenericParameterSyntax::MachineDeclaration
            | GenericParameterSyntax::MathematicalDefinition
            | GenericParameterSyntax::DataDeclaration
    );

    input = input.take_punctuation(PunctuationKind::Less, "<")?;
    let mut type_parameters = arena::HandleSpan::empty();
    let mut lifetime_parameters: Vec<Identifier> = Vec::new();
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
            let lifetime_spelling = lifetime_name.as_str(syntax_trees);
            if lifetime_parameters
                .iter()
                .any(|declared| declared.as_str(syntax_trees) == lifetime_spelling)
            {
                return Err(
                    next.error_here(format!("duplicate generic parameter `{lifetime_spelling}`"))
                );
            }
            lifetime_parameters.push(lifetime_name);
            input = next;

            if input.at_punctuation(PunctuationKind::Comma) {
                input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                continue;
            }
            break;
        }

        let (name, mut kind, next) = match input.current_word_spelling() {
            Some("some") if input.restarted_after_first().at_name_like() => {
                if !matches!(syntax, GenericParameterSyntax::DataDeclaration) {
                    return Err(
                        input.error_here("a `some` type binder belongs to a data declaration")
                    );
                }
                let input = input.take_contextual("some")?;
                let (name, input) = input.take_identifier()?;
                (name, TypeParameterKind::SomeType, input)
            }
            Some("const") => {
                let input = input.take_contextual("const")?;
                let (name, input) = input.take_identifier()?;
                let input = input.take_punctuation(PunctuationKind::Colon, ":")?;
                if input.at_keyword(tokens::KeywordKind::Machine) {
                    if !allow_inferred_machine_parameters {
                        return Err(input.error_here(
                            "static callable parameter is not allowed in this parameter list",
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
            }
            Some("machine") => {
                let machine_span = input.current_source_span();
                let after_machine = input.take_keyword(tokens::KeywordKind::Machine, "machine")?;
                let (name, _) = after_machine.take_identifier()?;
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
            _ => {
                let (name, input) = input.take_identifier()?;
                (name, TypeParameterKind::Type, input)
            }
        };
        saw_runtime_parameter = true;
        input = next;
        let name_spelling = name.as_str(syntax_trees);
        if lifetime_parameters
            .iter()
            .any(|declared| declared.as_str(syntax_trees) == name_spelling)
            || syntax_trees
                .items
                .type_parameters(type_parameters)
                .iter()
                .any(|declared| declared.name.as_str(syntax_trees) == name_spelling)
        {
            return Err(input.error_here(format!("duplicate generic parameter `{name_spelling}`")));
        }

        if matches!(kind, TypeParameterKind::Type) {
            if input.at_contextual("satisfies") {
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
                        "`<{rendered_name} satisfies {rendered_trait}>` was removed; write `const {rendered_name}: {rendered_trait}` instead"
                    ),
                    satisfies_span,
                ));
            }
            if input.at_punctuation(PunctuationKind::Colon) {
                let after_colon = input.take_punctuation(PunctuationKind::Colon, ":")?;
                if after_colon.at_identifier_then_contextual("satisfies") {
                    return Err(input.error_here(format!(
                        "a conformance has no data subject; write the evidence binder as `const {}: Trait<Data>`",
                        name.as_str(syntax_trees)
                    )));
                }
                // A trait's relation family `R: C -> C -> |proof|::Type` is the binder a
                // `R(left, right)` application in its requirements names; its arrow
                // domains are the family's parameters.
                if allow_proposition_parameters {
                    let (family, rest) =
                        crate::declarations::mathematical_bindings::parse_mathematical_type(
                            syntax_trees,
                            after_colon,
                        )?;
                    let contract = relation_family_signature(syntax_trees, &name, family)
                        .map_err(|message| rest.error_here(message))?;
                    kind = TypeParameterKind::Proposition {
                        contract: Some(contract),
                    };
                    input = rest;
                } else if allow_value_parameters {
                    let allow_family_arrows = matches!(
                        syntax,
                        GenericParameterSyntax::DataDeclaration
                            | GenericParameterSyntax::MachineDeclaration
                            | GenericParameterSyntax::MathematicalDefinition
                    );
                    let starts_grouped_arrow = allow_family_arrows
                        && after_colon.at_punctuation(PunctuationKind::LeftParen)
                        && !after_colon
                            .restarted_after_first()
                            .at_punctuation(PunctuationKind::RightParen);
                    if starts_grouped_arrow {
                        let (family, rest) =
                            crate::declarations::mathematical_bindings::parse_mathematical_type(
                                syntax_trees,
                                after_colon,
                            )?;
                        let contract = relation_family_signature(syntax_trees, &name, family)
                            .map_err(|message| rest.error_here(message))?;
                        kind = TypeParameterKind::Proposition {
                            contract: Some(contract),
                        };
                        input = rest;
                    } else {
                        let checkpoint = syntax_trees.append_checkpoint();
                        let (type_reference, rest) =
                            parse_type_reference_handle(syntax_trees, after_colon)?;
                        if allow_family_arrows && rest.at_punctuation(PunctuationKind::Arrow) {
                            syntax_trees.rewind_appended(checkpoint);
                            let (family, rest) =
                                crate::declarations::mathematical_bindings::parse_mathematical_type(
                                    syntax_trees,
                                    after_colon,
                                )?;
                            let contract = relation_family_signature(syntax_trees, &name, family)
                                .map_err(|message| rest.error_here(message))?;
                            kind = TypeParameterKind::Proposition {
                                contract: Some(contract),
                            };
                            input = rest;
                        } else {
                            kind = TypeParameterKind::Value { type_reference };
                            input = rest;
                        }
                    }
                } else {
                    let parameter = name.as_str(syntax_trees);
                    let bound = after_colon
                        .take_identifier()
                        .map(|(bound, _)| bound.as_str(syntax_trees).to_owned())
                        .unwrap_or_else(|_| "copy".to_owned());
                    return Err(input.error_here(format!(
                        "type parameter `{parameter}` takes property bounds in brackets after its name: write `{parameter} [{bound}]`, not `{parameter}: {bound}`"
                    )));
                }
            }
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

        let bounds = if input.at_punctuation(PunctuationKind::LeftBracket) {
            match kind {
                TypeParameterKind::Machine { .. } => {
                    return Err(input.error_here(
                        "a static callable parameter takes its contract as its type, not property brackets",
                    ));
                }
                TypeParameterKind::Proposition { .. } => {
                    return Err(input.error_here(
                        "a relation family takes its signature as its mathematical type, not property brackets",
                    ));
                }
                TypeParameterKind::Type
                | TypeParameterKind::Implementation
                | TypeParameterKind::Const { .. }
                | TypeParameterKind::Value { .. }
                | TypeParameterKind::Proof { .. }
                | TypeParameterKind::SomeType => {
                    let (bounds, next) = parse_property_brackets(input)?;
                    input = next;
                    bounds
                }
            }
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

    close_generic_parameter_list(input, lifetime_parameters, type_parameters)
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
    // The caller can reuse its trees after an error. Check the arrow chain
    // before committing any parameters, then follow its handles in order.
    let result = relation_family_result(syntax_trees, name, family)?;
    let mut parameters = HandleSpan::empty();
    let mut current = family;
    while let MathematicalTypeNode::Arrow {
        binder,
        domain,
        codomain,
    } = syntax_trees.items.mathematical_type(current)
    {
        let MathematicalTypeNode::Ordinary(domain) = syntax_trees.items.mathematical_type(*domain)
        else {
            unreachable!("validated relation domain");
        };
        let type_reference = *domain;
        current = *codomain;
        let parameter_name = binder
            .clone()
            .unwrap_or_else(|| positional_name(syntax_trees, name, parameters.count()));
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

fn relation_family_result(
    syntax_trees: &SyntaxTrees,
    name: &Identifier,
    family: syntax_trees::item::MathematicalTypeHandle,
) -> Result<syntax_trees::types::TypeReferenceHandle, String> {
    use syntax_trees::item::MathematicalTypeNode;

    let mut current = family;
    let result = loop {
        match syntax_trees.items.mathematical_type(current) {
            MathematicalTypeNode::Arrow {
                domain, codomain, ..
            } => {
                let MathematicalTypeNode::Ordinary(_) =
                    syntax_trees.items.mathematical_type(*domain)
                else {
                    return Err(format!(
                        "relation family `{}` takes ordinary types as its domains, \
                         not functions or applied families",
                        name.as_str(syntax_trees),
                    ));
                };
                current = *codomain;
            }
            MathematicalTypeNode::Ordinary(result) => break *result,
            MathematicalTypeNode::Application { .. } => {
                return Err(format!(
                    "relation family `{}` must end in its result sort, \
                     like `C -> C -> |proof|::Type`",
                    name.as_str(syntax_trees),
                ));
            }
        }
    };
    if current == family {
        return Err(format!(
            "`{0}: ...` in a trait declares a relation family, which needs at least \
             one domain, like `{0}: C -> C -> |proof|::Type`",
            name.as_str(syntax_trees),
        ));
    }
    Ok(result)
}

// Size the owned spelling once, including the separator and decimal ordinal.
fn positional_name(trees: &SyntaxTrees, family: &Identifier, position: u32) -> Identifier {
    use std::fmt::Write;

    let prefix = family.as_str(trees);
    let digits = position.max(1).ilog10() as usize + 1;
    let mut spelling = String::with_capacity(prefix.len() + 1 + digits);
    write!(spelling, "{prefix}#{position}").expect("writing to a string");
    Identifier::new(spelling, family.source_span())
}
