use crate::expressions::static_arguments::parse_static_argument_expression;
use crate::token_input::cursor::{Input, ParseResult};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::identifier::Identifier;
use syntax_trees::types::{
    DomainConstraint, FixedArrayLength, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
};
use tokens::PunctuationKind;

pub(crate) const INLINE_CALLABLE_TYPE_ERROR: &str =
    "declare the callable signature with `data Name = machine(...);` and use its alias here";

pub(crate) fn parse_static_name<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Identifier> {
    let (first, mut input) = input.take_path_head()?;
    if !input.at_path_member() {
        return Ok((first, input));
    }
    let mut name = first.as_str(&input).to_owned();
    let mut source_span = first.source_span();
    while input.at_path_member() {
        input = input.take_path_separator()?;
        let (member, rest) = input.take_identifier()?;
        name.push_str("::");
        name.push_str(member.as_str(&input));
        source_span.span.end = member.source_span().span.end;
        input = rest;
    }
    Ok((Identifier::new(name, source_span), input))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum TypePosition {
    Ordinary,
    BindingAnnotation,
    WithoutDomainSuffix,
}

pub(crate) fn parse_binding_type_reference<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    run_type_parser(
        syntax_trees,
        input,
        Step::EnterType {
            position: TypePosition::BindingAnnotation,
        },
        take_type_frames(input),
    )
}

pub(crate) fn parse_type_reference_handle<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    run_type_parser(
        syntax_trees,
        input,
        Step::EnterType {
            position: TypePosition::Ordinary,
        },
        take_type_frames(input),
    )
}

pub(crate) fn parse_cast_target_type_reference_handle<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    run_type_parser(
        syntax_trees,
        input,
        Step::EnterType {
            position: TypePosition::WithoutDomainSuffix,
        },
        take_type_frames(input),
    )
}

pub(crate) fn parse_named_type_reference<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    base_name: Identifier,
    input: Input<'tokens, 'source>,
    position: TypePosition,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    run_type_parser(
        syntax_trees,
        input,
        Step::NamedType {
            base_name,
            position,
        },
        take_type_frames(input),
    )
}

pub(crate) fn parse_static_argument_reference<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    run_type_parser(
        syntax_trees,
        input,
        Step::StaticArg,
        take_type_frames(input),
    )
}

pub(crate) fn parse_domain_argument_handles<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<TypeReferenceHandle>> {
    if !input.at_punctuation(PunctuationKind::Less) {
        return Ok((HandleSpan::empty(), input));
    }
    let mut input = input.take_punctuation(PunctuationKind::Less, "<")?;
    let mut arguments = Vec::new();
    loop {
        let (argument, rest) = parse_static_argument_reference(syntax_trees, input)?;
        input = rest;
        arguments.push(argument);
        if input.at_punctuation(PunctuationKind::Comma) {
            input = input.take_punctuation(PunctuationKind::Comma, ",")?;
            continue;
        }
        input = input.take_punctuation(PunctuationKind::Greater, ">")?;
        break;
    }
    Ok((
        syntax_trees
            .type_references
            .insert_type_reference_handles(arguments),
        input,
    ))
}

pub(crate) fn parse_type_reference_handle_allowing_borrow<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    let mut frames = take_type_frames(input);
    let input = if input.at_punctuation(PunctuationKind::At) {
        let ((lifetime, access), rest) = parse_borrow_prefix(input)?;
        frames.push(TypeFrame::Borrow { lifetime, access });
        rest
    } else {
        input
    };
    run_type_parser(
        syntax_trees,
        input,
        Step::EnterType {
            position: TypePosition::Ordinary,
        },
        frames,
    )
}

pub(crate) fn parse_optional_lifetime<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Option<syntax_trees::identifier::Identifier>> {
    if !input.at_punctuation(PunctuationKind::Apostrophe) {
        return Ok((None, input));
    }
    let input = input.take_punctuation(PunctuationKind::Apostrophe, "'")?;
    let (name, input) = input.take_identifier()?;
    Ok((Some(name), input))
}

enum Step {
    EnterType {
        position: TypePosition,
    },
    NamedType {
        base_name: Identifier,
        position: TypePosition,
    },
    NextGenericArg {
        base_name: Identifier,
        position: TypePosition,
        lifetime_arguments: Vec<Identifier>,
        arguments: Vec<TypeReferenceHandle>,
    },
    StaticArg,
    DomainSuffix {
        base_type: TypeReferenceHandle,
    },
    NextDomainConstraint {
        base_type: TypeReferenceHandle,
        constraints: Vec<TypeConstraintNode>,
    },
    Unwind(TypeReferenceHandle),
}

fn take_type_frames<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> Vec<TypeFrame<'tokens, 'source>> {
    input.file.map(|file| file.types.take()).unwrap_or_default()
}

pub(crate) enum TypeFrame<'tokens, 'source> {
    RestoreDepth {
        outer_depth: u16,
        outer_constant: bool,
    },
    Borrow {
        lifetime: Option<Identifier>,
        access: language_core::ReferenceAccess,
    },
    BracketElement {
        position: TypePosition,
    },
    NamedPostCheck {
        authored: Input<'tokens, 'source>,
        checkpoint: syntax_trees::SyntaxAppendCheckpoint,
        position: TypePosition,
    },
    GenericArg {
        base_name: Identifier,
        position: TypePosition,
        lifetime_arguments: Vec<Identifier>,
        arguments: Vec<TypeReferenceHandle>,
    },
    DomainArg {
        base_type: TypeReferenceHandle,
        constraints: Vec<TypeConstraintNode>,
        domain_name: Identifier,
        arguments: Vec<TypeReferenceHandle>,
    },
}

fn parse_borrow_prefix<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, (Option<Identifier>, language_core::ReferenceAccess)> {
    let input = input.take_punctuation(PunctuationKind::At, "@")?;
    let (lifetime, input) = parse_optional_lifetime(input)?;
    let (access, input) = input.take_reference_access()?;
    if input.at_contextual("relaxed") {
        return Err(input.error_here(
            "`@relaxed` is retired: invariant windows (ch11) supersede the \
                 relax surface -- take the ordinary reference",
        ));
    }
    Ok(((lifetime, access), input))
}

fn finish_named_type<'tokens, 'source>(
    type_reference: TypeReferenceHandle,
    input: Input<'tokens, 'source>,
    position: TypePosition,
) -> ParseResult<'tokens, 'source, Step> {
    if input.at_punctuation(PunctuationKind::LeftBracket) {
        return Err(input.error_here(
            "type brackets were removed; express scalar bounds in `requires` or `ensures` clauses instead",
        ));
    }
    let step = if position != TypePosition::WithoutDomainSuffix && input.at_contextual("in") {
        Step::DomainSuffix {
            base_type: type_reference,
        }
    } else {
        Step::Unwind(type_reference)
    };
    Ok((step, input))
}

fn finish_generic_arguments<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    base_name: Identifier,
    position: TypePosition,
    lifetime_arguments: Vec<Identifier>,
    arguments: Vec<TypeReferenceHandle>,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Step> {
    let input = input.take_punctuation(PunctuationKind::Greater, ">")?;
    let type_reference = match base_name.as_str(syntax_trees) {
        "Join" => {
            return Err(input.error_here(
                "`Join<T>` is retired: task activation returns a linear `Task<T>`; \
                 settle it with `finish()` or transfer it to another owner",
            ));
        }
        "Slice" if lifetime_arguments.is_empty() && arguments.len() == 1 => syntax_trees
            .type_references
            .insert(TypeReferenceNode::Slice {
                element_type: arguments[0],
            }),
        _ => {
            let arguments = if arguments.is_empty() {
                HandleSpan::empty()
            } else {
                syntax_trees
                    .type_references
                    .insert_type_reference_handles(arguments)
            };
            syntax_trees
                .type_references
                .insert(TypeReferenceNode::Generic {
                    base_name,
                    lifetime_arguments,
                    arguments,
                })
        }
    };
    finish_named_type(type_reference, input, position)
}

/// Parses nested type references (`@T`, `[T]`, `[T; N]`, `Name<...>`, and
/// `T in D<...>`) using an explicit heap frame stack so nesting depth uses
/// heap memory rather than host call-stack frames.
fn run_type_parser<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    mut step: Step,
    mut frames: Vec<TypeFrame<'tokens, 'source>>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    loop {
        match step {
            Step::EnterType { position } => {
                let outer_depth = input.depth();
                // Every expression a type contains (an array extent, a constant
                // argument, a range bound) is a constant position.
                let outer_constant = input.constant_position();
                input = input.with_constant_position(true).deepen()?;
                frames.push(TypeFrame::RestoreDepth {
                    outer_depth,
                    outer_constant,
                });

                match input.first_punctuation() {
                    Some(PunctuationKind::At) => {
                        let ((lifetime, access), rest) = parse_borrow_prefix(input)?;
                        input = rest;
                        frames.push(TypeFrame::Borrow { lifetime, access });
                        step = Step::EnterType { position };
                        continue;
                    }
                    Some(PunctuationKind::LeftParen) => {
                        let rest = input
                            .take_punctuation(PunctuationKind::LeftParen, "(")?
                            .take_punctuation(PunctuationKind::RightParen, ")")?;
                        input = rest;
                        step = Step::Unwind(syntax_trees.type_references.insert_unit());
                        continue;
                    }
                    Some(PunctuationKind::LeftBracket) => {
                        input = input.take_punctuation(PunctuationKind::LeftBracket, "[")?;
                        frames.push(TypeFrame::BracketElement { position });
                        step = Step::EnterType {
                            position: TypePosition::Ordinary,
                        };
                        continue;
                    }
                    _ => {}
                }
                match input.current_word_spelling() {
                    Some("machine") => {
                        return Err(input.error_here(INLINE_CALLABLE_TYPE_ERROR));
                    }
                    // Runtime trait selectors have no source meaning. Reject before
                    // producing a tree instead of carrying an obsolete selector type
                    // into resolution and eventually failing during elaboration.
                    Some("dyn") => {
                        return Err(input.error_here(
                            "`dyn` types are retired; use machine values and `some` packages",
                        ));
                    }
                    _ => {}
                }

                let authored = input;
                let (base_name, rest) = parse_static_name(input)?;
                if rest.at_punctuation(PunctuationKind::Less) {
                    let checkpoint = syntax_trees.append_checkpoint();
                    frames.push(TypeFrame::NamedPostCheck {
                        authored,
                        checkpoint,
                        position,
                    });
                    input = rest.take_punctuation(PunctuationKind::Less, "<")?;
                    step = Step::NextGenericArg {
                        base_name,
                        position,
                        lifetime_arguments: Vec::new(),
                        arguments: Vec::new(),
                    };
                } else {
                    let type_reference = syntax_trees.type_references.insert_named(base_name);
                    let (next_step, rest) = finish_named_type(type_reference, rest, position)?;
                    input = rest;
                    step = next_step;
                }
            }
            Step::NamedType {
                base_name,
                position,
            } => {
                if input.at_punctuation(PunctuationKind::Less) {
                    input = input.take_punctuation(PunctuationKind::Less, "<")?;
                    step = Step::NextGenericArg {
                        base_name,
                        position,
                        lifetime_arguments: Vec::new(),
                        arguments: Vec::new(),
                    };
                } else {
                    let type_reference = syntax_trees.type_references.insert_named(base_name);
                    let (next_step, rest) = finish_named_type(type_reference, input, position)?;
                    input = rest;
                    step = next_step;
                }
            }
            Step::NextGenericArg {
                base_name,
                position,
                mut lifetime_arguments,
                mut arguments,
            } => loop {
                if input.at_punctuation(PunctuationKind::Apostrophe) {
                    if !arguments.is_empty() {
                        return Err(input.error_here(
                            "lifetime arguments precede type, const, and machine arguments",
                        ));
                    }
                    let input_after_tick =
                        input.take_punctuation(PunctuationKind::Apostrophe, "'")?;
                    let (lifetime, rest) = input_after_tick.take_identifier()?;
                    lifetime_arguments.push(lifetime);
                    input = rest;
                    let Some(next) = input.take_comma()? else {
                        let (next_step, rest) = finish_generic_arguments(
                            syntax_trees,
                            base_name,
                            position,
                            lifetime_arguments,
                            arguments,
                            input,
                        )?;
                        input = rest;
                        step = next_step;
                        break;
                    };
                    input = next;
                    continue;
                }

                if input.at_contextual_then_name("some") {
                    if position != TypePosition::BindingAnnotation {
                        return Err(input.error_here(
                            "a `some` opening belongs to a parameter or local annotation",
                        ));
                    }
                    let (name, rest) = input.take_contextual("some")?.take_identifier()?;
                    arguments.push(
                        syntax_trees
                            .type_references
                            .insert(TypeReferenceNode::SomeOpening(name)),
                    );
                    input = rest;
                    let Some(next) = input.take_comma()? else {
                        let (next_step, rest) = finish_generic_arguments(
                            syntax_trees,
                            base_name,
                            position,
                            lifetime_arguments,
                            arguments,
                            input,
                        )?;
                        input = rest;
                        step = next_step;
                        break;
                    };
                    input = next;
                    continue;
                }

                frames.push(TypeFrame::GenericArg {
                    base_name,
                    position,
                    lifetime_arguments,
                    arguments,
                });
                step = Step::StaticArg;
                break;
            },
            Step::StaticArg => {
                let is_boolean_literal = match input.current_word_spelling() {
                    Some("machine") => {
                        return Err(input.error_here(INLINE_CALLABLE_TYPE_ERROR));
                    }
                    Some("true" | "false") => true,
                    _ => false,
                };
                let starts_const_punctuation = match input.first_punctuation() {
                    Some(
                        PunctuationKind::Minus
                        | PunctuationKind::Exclamation
                        | PunctuationKind::Tilde,
                    ) => true,
                    Some(PunctuationKind::LeftParen) => input
                        .take_punctuation(PunctuationKind::LeftParen, "(")
                        .is_ok_and(|rest| !rest.at_punctuation(PunctuationKind::RightParen)),
                    _ => false,
                };

                if is_boolean_literal
                    || starts_const_punctuation
                    || input.at_integer()
                    || input.at_float()
                {
                    let (expression, rest) = parse_static_argument_expression(syntax_trees, input)?
                        .ok_or_else(|| input.error_here("expected static argument expression"))?;
                    let handle = if let ExpressionNode::Name { .. } =
                        syntax_trees.expressions.expression(expression)
                    {
                        let name = Identifier::new(
                            syntax_trees.display_expression_name(expression),
                            syntax_trees.expressions.source_span(expression),
                        );
                        syntax_trees.type_references.insert_named(name)
                    } else {
                        syntax_trees
                            .type_references
                            .insert(TypeReferenceNode::ConstExpression(expression))
                    };
                    input = rest;
                    step = Step::Unwind(handle);
                } else if input.at_path_head() {
                    let (first, after_first) = input.take_path_head()?;
                    match after_first.first_punctuation() {
                        Some(PunctuationKind::Comma | PunctuationKind::Greater) => {
                            if first.as_str(&after_first) == "dyn" {
                                return Err(input.error_here(
                                    "`dyn` types are retired; use machine values and `some` packages",
                                ));
                            }
                            let _ = input.deepen()?;
                            let handle = syntax_trees.type_references.insert_named(first);
                            input = after_first;
                            step = Step::Unwind(handle);
                        }
                        Some(PunctuationKind::Less) => {
                            step = Step::EnterType {
                                position: TypePosition::Ordinary,
                            };
                        }
                        _ if after_first.at_contextual("in") => {
                            step = Step::EnterType {
                                position: TypePosition::Ordinary,
                            };
                        }
                        _ => {
                            let checkpoint = syntax_trees.append_checkpoint();
                            let const_expression =
                                parse_static_argument_expression(syntax_trees, input)?;
                            if let Some((expression, expression_rest)) = const_expression
                                && !matches!(
                                    syntax_trees.expressions.expression(expression),
                                    ExpressionNode::Name { .. }
                                )
                            {
                                let handle = syntax_trees
                                    .type_references
                                    .insert(TypeReferenceNode::ConstExpression(expression));
                                input = expression_rest;
                                step = Step::Unwind(handle);
                            } else {
                                syntax_trees.rewind_appended(checkpoint);
                                step = Step::EnterType {
                                    position: TypePosition::Ordinary,
                                };
                            }
                        }
                    }
                } else {
                    step = Step::EnterType {
                        position: TypePosition::Ordinary,
                    };
                }
            }
            Step::DomainSuffix { base_type } => {
                input = input.take_contextual("in")?;
                step = Step::NextDomainConstraint {
                    base_type,
                    constraints: Vec::new(),
                };
            }
            Step::NextDomainConstraint {
                base_type,
                mut constraints,
            } => loop {
                let (domain_name, rest) = parse_static_name(input)?;
                if rest.at_punctuation(PunctuationKind::Less) {
                    input = rest.take_punctuation(PunctuationKind::Less, "<")?;
                    frames.push(TypeFrame::DomainArg {
                        base_type,
                        constraints,
                        domain_name,
                        arguments: Vec::new(),
                    });
                    step = Step::StaticArg;
                    break;
                }
                // Parsing never consults name lookup: `in Wrapping` names a domain
                // like any other. Name resolution decides whether it is the package's
                // own declaration or core's arithmetic policy.
                constraints.push(TypeConstraintNode::Domain(DomainConstraint {
                    name: domain_name,
                    arguments: HandleSpan::empty(),
                }));
                if !rest.at_punctuation(PunctuationKind::Ampersand) {
                    let constraints = syntax_trees.type_references.insert_constraints(constraints);
                    let constrained =
                        syntax_trees
                            .type_references
                            .insert(TypeReferenceNode::Constrained {
                                base_type,
                                constraints,
                            });
                    input = rest;
                    step = Step::Unwind(constrained);
                    break;
                }
                input = rest.take_punctuation(PunctuationKind::Ampersand, "&")?;
            },
            Step::Unwind(mut current) => {
                let Some(frame) = frames.pop() else {
                    if let Some(file) = input.file {
                        file.types.set(frames);
                    }
                    return Ok((current, input));
                };
                match frame {
                    TypeFrame::RestoreDepth {
                        outer_depth,
                        outer_constant,
                    } => {
                        input = input
                            .with_depth(outer_depth)
                            .with_constant_position(outer_constant);
                        step = Step::Unwind(current);
                    }
                    TypeFrame::Borrow { lifetime, access } => {
                        current =
                            syntax_trees
                                .type_references
                                .insert(TypeReferenceNode::Reference {
                                    referee: current,
                                    access,
                                    lifetime,
                                });
                        step = Step::Unwind(current);
                    }
                    TypeFrame::BracketElement { position } => {
                        let type_reference = if input.at_punctuation(PunctuationKind::Semicolon) {
                            let rest = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
                            let (expression, rest) =
                                crate::expressions::parse::parse_expression_handle(
                                    syntax_trees,
                                    rest,
                                )?;
                            let length = match syntax_trees.expressions.expression(expression) {
                                ExpressionNode::Integer(value) => {
                                    match value.canonical_spelling().as_str().parse::<usize>() {
                                        Ok(value) => FixedArrayLength::Literal(value),
                                        Err(_) => {
                                            let use_type = syntax_trees.type_references.insert(
                                                TypeReferenceNode::ConstExpression(expression),
                                            );
                                            FixedArrayLength::Expression(use_type)
                                        }
                                    }
                                }
                                ExpressionNode::Name {
                                    members: path,
                                    application: path_application,
                                } if path_application.is_none() => {
                                    let members = syntax_trees
                                        .expressions
                                        .identifier_path_members(path.to_owned());
                                    let name = if let [single] = members {
                                        single.clone()
                                    } else {
                                        Identifier::from_path(syntax_trees, members)
                                    };
                                    FixedArrayLength::ConstParameter(name)
                                }
                                _ => {
                                    let use_type = syntax_trees
                                        .type_references
                                        .insert(TypeReferenceNode::ConstExpression(expression));
                                    FixedArrayLength::Expression(use_type)
                                }
                            };
                            input = rest.take_punctuation(PunctuationKind::RightBracket, "]")?;
                            syntax_trees
                                .type_references
                                .insert(TypeReferenceNode::FixedArray {
                                    element_type: current,
                                    length,
                                })
                        } else {
                            let type_reference =
                                syntax_trees
                                    .type_references
                                    .insert(TypeReferenceNode::Slice {
                                        element_type: current,
                                    });
                            input = input.take_punctuation(PunctuationKind::RightBracket, "]")?;
                            type_reference
                        };
                        step = if position != TypePosition::WithoutDomainSuffix
                            && input.at_contextual("in")
                        {
                            Step::DomainSuffix {
                                base_type: type_reference,
                            }
                        } else {
                            Step::Unwind(type_reference)
                        };
                    }
                    TypeFrame::NamedPostCheck {
                        authored,
                        checkpoint,
                        position,
                    } => {
                        if !input.at_path_member() {
                            step = Step::Unwind(current);
                            continue;
                        }
                        // An application followed by a member cannot be flattened into the
                        // ordinary Generic node: Trait<T>::member and Trait::member<T>
                        // apply different declarations. Reuse the scoped selection syntax.
                        syntax_trees.rewind_appended(checkpoint);
                        let Some((selection, rest)) =
                            crate::expressions::postfix::parse_static_name_selection(
                                syntax_trees,
                                authored,
                            )?
                        else {
                            return Err(authored.error_here("expected a scoped type selection"));
                        };
                        let reference = syntax_trees
                            .type_references
                            .insert(TypeReferenceNode::StaticSelection(Box::new(selection)));
                        input = rest;
                        step = if position != TypePosition::WithoutDomainSuffix
                            && input.at_contextual("in")
                        {
                            Step::DomainSuffix {
                                base_type: reference,
                            }
                        } else {
                            Step::Unwind(reference)
                        };
                    }
                    TypeFrame::GenericArg {
                        base_name,
                        position,
                        lifetime_arguments,
                        mut arguments,
                    } => {
                        arguments.push(current);
                        if let Some(next) = input.take_comma()? {
                            input = next;
                            step = Step::NextGenericArg {
                                base_name,
                                position,
                                lifetime_arguments,
                                arguments,
                            };
                        } else {
                            let (next_step, rest) = finish_generic_arguments(
                                syntax_trees,
                                base_name,
                                position,
                                lifetime_arguments,
                                arguments,
                                input,
                            )?;
                            input = rest;
                            step = next_step;
                        }
                    }
                    TypeFrame::DomainArg {
                        base_type,
                        mut constraints,
                        domain_name,
                        mut arguments,
                    } => {
                        arguments.push(current);
                        if input.at_punctuation(PunctuationKind::Comma) {
                            input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                            frames.push(TypeFrame::DomainArg {
                                base_type,
                                constraints,
                                domain_name,
                                arguments,
                            });
                            step = Step::StaticArg;
                        } else {
                            input = input.take_punctuation(PunctuationKind::Greater, ">")?;
                            let arguments = syntax_trees
                                .type_references
                                .insert_type_reference_handles(arguments);
                            constraints.push(TypeConstraintNode::Domain(DomainConstraint {
                                name: domain_name,
                                arguments,
                            }));
                            if input.at_punctuation(PunctuationKind::Ampersand) {
                                input = input.take_punctuation(PunctuationKind::Ampersand, "&")?;
                                step = Step::NextDomainConstraint {
                                    base_type,
                                    constraints,
                                };
                            } else {
                                let constraints =
                                    syntax_trees.type_references.insert_constraints(constraints);
                                let constrained = syntax_trees.type_references.insert(
                                    TypeReferenceNode::Constrained {
                                        base_type,
                                        constraints,
                                    },
                                );
                                step = Step::Unwind(constrained);
                            }
                        }
                    }
                }
            }
        }
    }
}
