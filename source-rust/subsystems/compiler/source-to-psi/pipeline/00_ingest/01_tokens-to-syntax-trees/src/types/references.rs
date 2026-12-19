// Parses type references (`@T`, `[T]`, `[T; N]`, `Name<...>`, `T in D<...>`) using a reusable heap frame stack (`TypeParser`) so deep nesting never overflows the host call stack.

use crate::expressions::static_arguments::parse_static_argument_expression;
use crate::token_input::cursor::{Input, ParseResult};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode};
use syntax_trees::identifier::Identifier;
use syntax_trees::types::{
    DomainConstraint, FixedArrayLength, TypeReferenceHandle, TypeReferenceNode,
};
use tokens::PunctuationKind;

pub(crate) const INLINE_CALLABLE_TYPE_ERROR: &str =
    "declare the callable signature with `data Name = machine(...);` and use its alias here";

pub(crate) fn parse_static_name<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Identifier> {
    let (qualifier, declaration) = input.take_optional_file_qualifier()?;
    let (first, after_first) = declaration.take_identifier()?;
    // Measure the members before normalizing trivia. A rejected suffix
    // must not publish the alias or allocate a spelling for the head.
    let mut spelling_length = first.source_span().span.len();
    let mut rest = after_first;
    while rest.at_path_member() {
        let (member, after_member) = rest.take_path_separator()?.take_identifier()?;
        spelling_length += "::".len() + member.source_span().span.len();
        rest = after_member;
    }
    let name = match qualifier {
        Some(alias) => input.file_qualified_name_until(rest, alias, spelling_length),
        None if rest.token_position() == after_first.token_position() => first,
        None => input.path_name_until(rest, spelling_length),
    };
    Ok((name, rest))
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
        take_type_parser(input),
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
        take_type_parser(input),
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
        take_type_parser(input),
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
        take_type_parser(input),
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
        take_type_parser(input),
    )
}

pub(crate) fn parse_domain_argument_handles<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<TypeReferenceHandle>> {
    if !input.at_punctuation(PunctuationKind::Less) {
        return Ok((HandleSpan::empty(), input));
    }
    let input = input.take_punctuation(PunctuationKind::Less, "<")?;
    parse_type_list(syntax_trees, input, TypeList::DomainArguments)
}

const LATE_LIFETIME_ARGUMENT: &str =
    "lifetime arguments precede type, const, and machine arguments";

pub(crate) enum TypeList {
    TraitParents,
    TraitArguments,
    DomainArguments,
}

// Keep preceding siblings below the current type's scratch suffix. Nested
// applications publish first, leaving the outer list contiguous.
pub(crate) fn parse_type_list<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    list: TypeList,
) -> ParseResult<'tokens, 'source, HandleSpan<TypeReferenceHandle>> {
    let mut parser = take_type_parser(input);
    loop {
        let (entry, separator, spelling) = match list {
            TypeList::TraitParents => (
                Step::EnterType {
                    position: TypePosition::Ordinary,
                },
                PunctuationKind::Plus,
                "+",
            ),
            TypeList::TraitArguments if input.at_punctuation(PunctuationKind::Apostrophe) => {
                return Err(input.error_here(LATE_LIFETIME_ARGUMENT));
            }
            TypeList::TraitArguments | TypeList::DomainArguments => {
                (Step::StaticArg, PunctuationKind::Comma, ",")
            }
        };
        let (current, rest) = parse_reference(syntax_trees, input, entry, &mut parser)?;
        if rest.at_punctuation(separator) {
            parser.pending_arguments.push(current);
            input = rest.take_punctuation(separator, spelling)?;
            continue;
        }
        let rest = match list {
            TypeList::TraitParents => rest,
            TypeList::TraitArguments | TypeList::DomainArguments => {
                rest.take_punctuation(PunctuationKind::Greater, ">")?
            }
        };
        let handles = syntax_trees
            .type_references
            .insert_type_reference_handles(parser.pending_arguments.drain(..).chain([current]));
        return_type_parser(parser, rest);
        return Ok((handles, rest));
    }
}

pub(crate) fn parse_type_reference_handle_allowing_borrow<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    let mut parser = take_type_parser(input);
    let input = if input.at_punctuation(PunctuationKind::At) {
        let ((lifetime, access), rest) = parse_borrow_prefix(input)?;
        parser.frames.push(TypeFrame::Borrow { lifetime, access });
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
        parser,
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
        argument_start: usize,
    },
    StaticArg,
    DomainSuffix {
        base_type: TypeReferenceHandle,
    },
    NextDomainConstraint {
        base_type: TypeReferenceHandle,
        constraint_start: usize,
    },
    Unwind(TypeReferenceHandle),
}

// Only a comma or ampersand suspends a row. Each frame drains its own
// suffix and publishes the closing argument or constraint directly.
#[derive(Default)]
pub(crate) struct TypeParser<'tokens, 'source> {
    frames: Vec<TypeFrame<'tokens, 'source>>, // Explicit continuation stack; must be empty when returned to `FileContext`.
    pending_arguments: Vec<TypeReferenceHandle>, // Shared scratch across nested generic/domain argument lists; each frame drains `argument_start..` on close.
    pending_constraints: Vec<DomainConstraint>, // Shared scratch for `in A & B` domain chains; each `NextDomainConstraint` drains `constraint_start..` on close.
}

fn take_type_parser<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> TypeParser<'tokens, 'source> {
    input.file.map(|file| file.types.take()).unwrap_or_default()
}

fn return_type_parser<'tokens, 'source>(
    parser: TypeParser<'tokens, 'source>,
    input: Input<'tokens, 'source>,
) {
    debug_assert!(
        parser.frames.is_empty()
            && parser.pending_arguments.is_empty()
            && parser.pending_constraints.is_empty()
    );
    if let Some(file) = input.file {
        file.types.set(parser);
    }
}

enum TypeFrame<'tokens, 'source> {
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
        argument_start: usize,
    },
    DomainArg {
        base_type: TypeReferenceHandle,
        constraint_start: usize,
        domain_name: Identifier,
        argument_start: usize,
    },
}

fn parse_borrow_prefix<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, (Option<Identifier>, language_core::ReferenceAccess)> {
    let input = input.take_punctuation(PunctuationKind::At, "@")?;
    let (lifetime, input) = parse_optional_lifetime(input)?;
    let (access, input) = input.take_reference_access();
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
    preceding: std::vec::Drain<'_, TypeReferenceHandle>,
    last: TypeReferenceHandle,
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
        "Slice"
            if lifetime_arguments.is_empty()
                && preceding.as_slice().is_empty()
                && last.is_valid() =>
        {
            syntax_trees
                .type_references
                .insert(TypeReferenceNode::Slice { element_type: last })
        }
        _ => {
            let arguments = if last.is_valid() {
                syntax_trees
                    .type_references
                    .insert_type_reference_handles(preceding.chain([last]))
            } else {
                debug_assert!(preceding.as_slice().is_empty());
                HandleSpan::empty()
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

// Name resolution decides whether `in Wrapping` names the package's own
// declaration or core's arithmetic policy. Both use the same domain chain.
fn finish_domain<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    base_type: TypeReferenceHandle,
    pending_constraints: &mut Vec<DomainConstraint>,
    constraint_start: usize,
    domain: DomainConstraint,
) -> ParseResult<'tokens, 'source, Step> {
    if input.at_punctuation(PunctuationKind::Ampersand) {
        let rest = input.take_punctuation(PunctuationKind::Ampersand, "&")?;
        pending_constraints.push(domain);
        return Ok((
            Step::NextDomainConstraint {
                base_type,
                constraint_start,
            },
            rest,
        ));
    }
    let types = &mut syntax_trees.type_references;
    let constraints = types.insert_constraints(
        pending_constraints
            .drain(constraint_start..)
            .chain([domain]),
    );
    Ok((
        Step::Unwind(types.insert_constrained(base_type, constraints)),
        input,
    ))
}

fn fixed_array_length(trees: &mut SyntaxTrees, expression: ExpressionHandle) -> FixedArrayLength {
    match trees.expressions.expression(expression) {
        ExpressionNode::Integer(value) => {
            // Only decimal magnitudes that fit usize are literal lengths.
            // Preserve other radices and oversized values for constant evaluation.
            if let Some(length) = value
                .decimal_value_i128()
                .and_then(|n| usize::try_from(n).ok())
            {
                return FixedArrayLength::Literal(length);
            }
        }
        ExpressionNode::Name {
            members,
            application: None,
        } => {
            let path = trees.expressions.identifier_path_members(*members);
            return FixedArrayLength::ConstParameter(Identifier::from_path(trees, path));
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Binary(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Call(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
    }
    FixedArrayLength::Expression(
        trees
            .type_references
            .insert(TypeReferenceNode::ConstExpression(expression)),
    )
}

fn run_type_parser<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    step: Step,
    mut parser: TypeParser<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    let outer_call_depth = input.call_depth();
    let input = input.deepen_call()?;
    let (handle, rest) = parse_reference(syntax_trees, input, step, &mut parser)?;
    let rest = rest.with_call_depth(outer_call_depth);
    return_type_parser(parser, rest);
    Ok((handle, rest))
}

/// Parses nested type references (`@T`, `[T]`, `[T; N]`, `Name<...>`, and
/// `T in D<...>`) using an explicit heap frame stack so nesting depth uses
/// heap memory rather than host call-stack frames.
fn parse_reference<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    mut step: Step,
    parser: &mut TypeParser<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    let TypeParser {
        frames,
        pending_arguments,
        pending_constraints,
    } = parser;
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
                        argument_start: pending_arguments.len(),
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
                        argument_start: pending_arguments.len(),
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
                argument_start,
            } => loop {
                if input.at_punctuation(PunctuationKind::Apostrophe) {
                    if pending_arguments.len() != argument_start {
                        return Err(input.error_here(LATE_LIFETIME_ARGUMENT));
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
                            pending_arguments.drain(argument_start..),
                            TypeReferenceHandle::invalid(),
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
                    input = rest;
                    step = Step::Unwind(
                        syntax_trees
                            .type_references
                            .insert(TypeReferenceNode::SomeOpening(name)),
                    );
                } else {
                    step = Step::StaticArg;
                }
                frames.push(TypeFrame::GenericArg {
                    base_name,
                    position,
                    lifetime_arguments,
                    argument_start,
                });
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
                    Some(PunctuationKind::LeftParen) => !input
                        .after_raw_prefix(1)
                        .at_punctuation(PunctuationKind::RightParen),
                    _ => false,
                };

                if is_boolean_literal || starts_const_punctuation || input.at_numeric() {
                    let checkpoint = syntax_trees.append_checkpoint();
                    let Some((expression, rest)) =
                        parse_static_argument_expression(syntax_trees, input)
                    else {
                        syntax_trees.rewind_appended(checkpoint);
                        return Err(input.error_here("expected static argument expression"));
                    };
                    let handle = match syntax_trees.expressions.expression(expression) {
                        ExpressionNode::Name {
                            members,
                            application: None,
                        } => {
                            let path = syntax_trees.expressions.identifier_path_members(*members);
                            let name = Identifier::from_path(syntax_trees, path);
                            syntax_trees.rewind_appended(checkpoint);
                            syntax_trees.type_references.insert_named(name)
                        }
                        ExpressionNode::Name {
                            members,
                            application: Some(application),
                        } => {
                            let path = syntax_trees.expressions.identifier_path_members(*members);
                            let authored = input
                                .identifier_at(syntax_trees.expressions.source_span(expression));
                            let name = application.display_identifier(syntax_trees, path, authored);
                            syntax_trees.type_references.insert_named(name)
                        }
                        ExpressionNode::Match(_)
                        | ExpressionNode::Block(_)
                        | ExpressionNode::SavedSubject(_)
                        | ExpressionNode::ArrayLiteral(_)
                        | ExpressionNode::Atomic(_)
                        | ExpressionNode::Binary(_)
                        | ExpressionNode::Boolean(_)
                        | ExpressionNode::Cast(_)
                        | ExpressionNode::Call(_)
                        | ExpressionNode::Float(_)
                        | ExpressionNode::UndeterminedNaN(_)
                        | ExpressionNode::Indexed(_)
                        | ExpressionNode::Integer(_)
                        | ExpressionNode::Membership(_)
                        | ExpressionNode::Member(_)
                        | ExpressionNode::Borrow(_)
                        | ExpressionNode::Range(_)
                        | ExpressionNode::RequirementBinding(_)
                        | ExpressionNode::StructLiteral(_)
                        | ExpressionNode::String(_)
                        | ExpressionNode::Unary(_)
                        | ExpressionNode::TypeExpression(_)
                        | ExpressionNode::ZeroValue(_) => syntax_trees
                            .type_references
                            .insert(TypeReferenceNode::ConstExpression(expression)),
                    };
                    input = rest;
                    step = Step::Unwind(handle);
                } else if input.at_path_head() {
                    let (first, after_first) =
                        input.after_optional_file_qualifier()?.take_identifier()?;
                    match after_first.first_punctuation() {
                        Some(PunctuationKind::Comma | PunctuationKind::Greater)
                            if !input.at_punctuation(PunctuationKind::Pipe) =>
                        {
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
                        // The type parser retains the qualifier on a named type.
                        Some(
                            PunctuationKind::Comma
                            | PunctuationKind::Greater
                            | PunctuationKind::Less,
                        ) => {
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
                                parse_static_argument_expression(syntax_trees, input);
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
                    constraint_start: pending_constraints.len(),
                };
            }
            Step::NextDomainConstraint {
                base_type,
                constraint_start,
            } => {
                let (domain_name, rest) = parse_static_name(input)?;
                if rest.at_punctuation(PunctuationKind::Less) {
                    input = rest.take_punctuation(PunctuationKind::Less, "<")?;
                    frames.push(TypeFrame::DomainArg {
                        base_type,
                        constraint_start,
                        domain_name,
                        argument_start: pending_arguments.len(),
                    });
                    step = Step::StaticArg;
                    continue;
                }
                (step, input) = finish_domain(
                    syntax_trees,
                    rest,
                    base_type,
                    pending_constraints,
                    constraint_start,
                    DomainConstraint {
                        name: domain_name,
                        arguments: HandleSpan::empty(),
                    },
                )?;
            }
            Step::Unwind(mut current) => {
                let Some(frame) = frames.pop() else {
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
                            let length = fixed_array_length(syntax_trees, expression);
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
                        argument_start,
                    } => {
                        if let Some(next) = input.take_comma()? {
                            pending_arguments.push(current);
                            input = next;
                            step = Step::NextGenericArg {
                                base_name,
                                position,
                                lifetime_arguments,
                                argument_start,
                            };
                        } else {
                            let (next_step, rest) = finish_generic_arguments(
                                syntax_trees,
                                base_name,
                                position,
                                lifetime_arguments,
                                pending_arguments.drain(argument_start..),
                                current,
                                input,
                            )?;
                            input = rest;
                            step = next_step;
                        }
                    }
                    TypeFrame::DomainArg {
                        base_type,
                        constraint_start,
                        domain_name,
                        argument_start,
                    } => {
                        if let Some(next) = input.take_comma()? {
                            pending_arguments.push(current);
                            input = next;
                            frames.push(TypeFrame::DomainArg {
                                base_type,
                                constraint_start,
                                domain_name,
                                argument_start,
                            });
                            step = Step::StaticArg;
                        } else {
                            input = input.take_punctuation(PunctuationKind::Greater, ">")?;
                            let arguments =
                                syntax_trees.type_references.insert_type_reference_handles(
                                    pending_arguments.drain(argument_start..).chain([current]),
                                );
                            (step, input) = finish_domain(
                                syntax_trees,
                                input,
                                base_type,
                                pending_constraints,
                                constraint_start,
                                DomainConstraint {
                                    name: domain_name,
                                    arguments,
                                },
                            )?;
                        }
                    }
                }
            }
        }
    }
}
