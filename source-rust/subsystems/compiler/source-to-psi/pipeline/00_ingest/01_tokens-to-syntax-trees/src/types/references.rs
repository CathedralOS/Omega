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
use tokens::{KeywordKind, PunctuationKind};

fn reject_plain_boolean(name: &Identifier, input: Input<'_, '_>) -> Result<(), crate::ParseError> {
    if name.as_str(&input) == "bool" {
        return Err(crate::ParseError::with_kind(
            crate::ParseRefusalKind::RetiredSyntax,
            "Plain `bool` is not supported. Use `bool8` for byte-sized storage or `bool1` for a single bit in a packed layout.",
            name.source_span(),
        ));
    }
    Ok(())
}

pub(crate) const INLINE_CALLABLE_TYPE_ERROR: &str =
    "declare the callable signature with `data Name = machine(...);` and use its alias here";

#[inline]
pub(crate) fn parse_static_name<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Identifier> {
    const COLON_COLON: u8 =
        tokens::CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
    if let Some(code) = input.first_compact_kind()
        && code.is_identifier_for_parser()
    {
        let span = input.current_source_span();
        let after_first = input.after_raw_prefix(1);
        if after_first.first_compact_kind().map(|kind| kind.0) != Some(COLON_COLON) {
            return Ok((input.identifier_at(span), after_first));
        }
    }
    parse_static_name_qualified(input)
}

fn parse_static_name_qualified<'tokens, 'source>(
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

/// Zero-allocation fast path for plain single-identifier types (`u64`, `bool8`, `MyType`)
/// with no `@`, `[`, `(`, `|`, `::`, `<`, or `in` suffix. Preserves exact depth and
/// retired-syntax (`bool`, `dyn`, `T[...]`) checks while skipping `TypeParser` checkout.
#[inline]
fn try_parse_simple_named_type<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    position: TypePosition,
) -> Option<ParseResult<'tokens, 'source, TypeReferenceHandle>> {
    use tokens::CompactTokenKind;
    const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
    const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
    const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);

    let code = input.first_compact_kind()?;
    if !code.is_identifier_for_parser() {
        return None;
    }
    if input.depth() >= crate::token_input::cursor::MAX_NESTING_DEPTH
        || input.call_depth() >= crate::token_input::cursor::MAX_CALL_DEPTH
    {
        return None;
    }
    let after_first = input.after_raw_prefix(1);
    let next_code = after_first.first_compact_kind().map(|kind| kind.0);
    if matches!(next_code, Some(COLON_COLON | LESS | LEFT_BRACKET)) {
        return None;
    }
    let source_span = input.current_source_span();
    let bytes = input.first_spelling_bytes().unwrap_or_default();
    if (bytes.len() == 4 && bytes == b"bool") || (bytes.len() == 3 && bytes == b"dyn") {
        return None;
    }
    if position != TypePosition::WithoutDomainSuffix
        && next_code == Some(CompactTokenKind::IDENTIFIER)
        && after_first.first_spelling_bytes() == Some(b"in")
    {
        return None;
    }
    let name = input.identifier_at(source_span);
    let handle = syntax_trees.type_references.insert_named(name);
    Some(Ok((handle, after_first)))
}

#[inline]
pub(crate) fn parse_binding_type_reference<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    if let Some(fast) =
        try_parse_simple_named_type(syntax_trees, input, TypePosition::BindingAnnotation)
    {
        return fast;
    }
    run_type_parser(
        syntax_trees,
        input,
        Step::EnterType {
            position: TypePosition::BindingAnnotation,
        },
        take_type_parser(input),
    )
}

#[inline]
pub(crate) fn parse_type_reference_handle<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    if let Some(fast) = try_parse_simple_named_type(syntax_trees, input, TypePosition::Ordinary) {
        return fast;
    }
    run_type_parser(
        syntax_trees,
        input,
        Step::EnterType {
            position: TypePosition::Ordinary,
        },
        take_type_parser(input),
    )
}

#[inline]
pub(crate) fn parse_cast_target_type_reference_handle<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    if let Some(fast) =
        try_parse_simple_named_type(syntax_trees, input, TypePosition::WithoutDomainSuffix)
    {
        return fast;
    }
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
pub(crate) struct TypeParser {
    frames: Vec<TypeFrame>, // Explicit continuation stack; must be empty when returned to `FileContext`.
    pending_arguments: Vec<TypeReferenceHandle>, // Shared scratch across nested generic/domain argument lists; each frame drains `argument_start..` on close.
    pending_constraints: Vec<DomainConstraint>, // Shared scratch for `in A & B` domain chains; each `NextDomainConstraint` drains `constraint_start..` on close.
    pending_checkpoints: Vec<syntax_trees::SyntaxAppendCheckpoint>, // Side stack keeping large checkpoints out of `TypeFrame`.
}

impl TypeParser {
    pub(crate) fn clear_scratch(&mut self) {
        self.frames.clear();
        self.pending_arguments.clear();
        self.pending_constraints.clear();
        self.pending_checkpoints.clear();
    }
}

#[cold]
#[inline(never)]
fn take_nested_type_parser(file: &crate::FileContext<'_>) -> Box<TypeParser> {
    file.nested_types
        .borrow_mut()
        .pop()
        .unwrap_or_else(|| Box::new(TypeParser::default()))
}

#[cold]
#[inline(never)]
fn store_nested_type_parser(file: &crate::FileContext<'_>, parser: Box<TypeParser>) {
    file.nested_types.borrow_mut().push(parser);
}

#[inline]
fn take_type_parser(input: Input<'_, '_>) -> Box<TypeParser> {
    match input.file {
        Some(file) => file
            .types
            .take()
            .unwrap_or_else(|| take_nested_type_parser(file)),
        None => Box::new(TypeParser::default()),
    }
}

#[inline]
fn return_type_parser(parser: Box<TypeParser>, input: Input<'_, '_>) {
    debug_assert!(
        parser.frames.is_empty()
            && parser.pending_arguments.is_empty()
            && parser.pending_constraints.is_empty()
            && parser.pending_checkpoints.is_empty()
    );
    if let Some(file) = input.file
        && let Some(previous) = file.types.replace(Some(parser))
    {
        store_nested_type_parser(file, previous);
    }
}

enum TypeFrame {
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
        authored_start: u32,
        authored_depth: u16,
        authored_constant: bool,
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
                .and_then(|decimal_value| usize::try_from(decimal_value).ok())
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
    mut parser: Box<TypeParser>,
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
    parser: &mut TypeParser,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    let TypeParser {
        frames,
        pending_arguments,
        pending_constraints,
        pending_checkpoints,
    } = parser;
    loop {
        match step {
            Step::EnterType { position } => {
                use tokens::CompactTokenKind;
                const AT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::At);
                const LEFT_PAREN: u8 =
                    CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
                const LEFT_BRACKET: u8 =
                    CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
                const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
                const MACHINE: u8 = CompactTokenKind::encode_keyword(KeywordKind::Machine);

                let outer_depth = input.depth();
                // Every expression a type contains (an array extent, a constant
                // argument, a range bound) is a constant position.
                let outer_constant = input.constant_position();
                input = input.with_constant_position(true).deepen()?;

                if let Some(code) = input.first_compact_kind() {
                    match code.0 {
                        AT => {
                            let ((lifetime, access), rest) = parse_borrow_prefix(input)?;
                            input = rest;
                            frames.push(TypeFrame::RestoreDepth {
                                outer_depth,
                                outer_constant,
                            });
                            frames.push(TypeFrame::Borrow { lifetime, access });
                            step = Step::EnterType { position };
                            continue;
                        }
                        LEFT_PAREN => {
                            let rest = input
                                .after_raw_prefix(1)
                                .take_punctuation(PunctuationKind::RightParen, ")")?;
                            let handle = syntax_trees.type_references.insert_unit();
                            input = rest
                                .with_depth(outer_depth)
                                .with_constant_position(outer_constant);
                            if frames.is_empty() {
                                return Ok((handle, input));
                            }
                            step = Step::Unwind(handle);
                            continue;
                        }
                        LEFT_BRACKET => {
                            input = input.after_raw_prefix(1);
                            frames.push(TypeFrame::RestoreDepth {
                                outer_depth,
                                outer_constant,
                            });
                            frames.push(TypeFrame::BracketElement { position });
                            step = Step::EnterType {
                                position: TypePosition::Ordinary,
                            };
                            continue;
                        }
                        MACHINE => {
                            return Err(input.error_here(INLINE_CALLABLE_TYPE_ERROR));
                        }
                        CompactTokenKind::IDENTIFIER
                            if input.first_spelling_bytes() == Some(b"dyn") =>
                        {
                            // Runtime trait selectors have no source meaning. Reject before
                            // producing a tree instead of carrying an obsolete selector type
                            // into resolution and eventually failing during elaboration.
                            return Err(input.error_here(
                                "`dyn` types are retired; use machine values and `some` packages",
                            ));
                        }
                        _ => {}
                    }
                }

                let authored_start = input.token_position();
                let authored_depth = input.depth();
                let authored_constant = input.constant_position();
                let (base_name, rest) = parse_static_name(input)?;
                let rest_code = rest.first_compact_kind().map(|kind| kind.0);
                if rest_code == Some(LESS) {
                    frames.push(TypeFrame::RestoreDepth {
                        outer_depth,
                        outer_constant,
                    });
                    if crate::token_input::delimiters::closing_angle(
                        rest.compact_kinds(),
                        crate::token_input::delimiters::BraceRole::BodyBoundary,
                    )
                    .is_some_and(|closing| rest.after_raw_prefix(closing + 1).at_path_member())
                    {
                        pending_checkpoints.push(syntax_trees.append_checkpoint());
                        frames.push(TypeFrame::NamedPostCheck {
                            authored_start,
                            authored_depth,
                            authored_constant,
                            position,
                        });
                    }
                    input = rest.after_raw_prefix(1);
                    step = Step::NextGenericArg {
                        base_name,
                        position,
                        lifetime_arguments: Vec::new(),
                        argument_start: pending_arguments.len(),
                    };
                } else {
                    reject_plain_boolean(&base_name, input)?;
                    let type_reference = syntax_trees.type_references.insert_named(base_name);
                    if rest_code == Some(LEFT_BRACKET) {
                        return Err(rest.error_here(
                            "type brackets were removed; express scalar bounds in `requires` or `ensures` clauses instead",
                        ));
                    }
                    if position != TypePosition::WithoutDomainSuffix
                        && rest_code == Some(CompactTokenKind::IDENTIFIER)
                        && rest.first_spelling_bytes() == Some(b"in")
                    {
                        frames.push(TypeFrame::RestoreDepth {
                            outer_depth,
                            outer_constant,
                        });
                        input = rest;
                        step = Step::DomainSuffix {
                            base_type: type_reference,
                        };
                    } else {
                        input = rest
                            .with_depth(outer_depth)
                            .with_constant_position(outer_constant);
                        if frames.is_empty() {
                            return Ok((type_reference, input));
                        }
                        step = Step::Unwind(type_reference);
                    }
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
                    reject_plain_boolean(&base_name, input)?;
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
                if input.at_keyword(KeywordKind::Machine) {
                    return Err(input.error_here(INLINE_CALLABLE_TYPE_ERROR));
                }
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

                if input.at_boolean_literal() || starts_const_punctuation || input.at_numeric() {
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
                            reject_plain_boolean(&first, input)?;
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
            Step::Unwind(mut current) => loop {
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
                        continue;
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
                        continue;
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
                        if position != TypePosition::WithoutDomainSuffix
                            && input.at_contextual("in")
                        {
                            step = Step::DomainSuffix {
                                base_type: type_reference,
                            };
                            break;
                        }
                        current = type_reference;
                        continue;
                    }
                    TypeFrame::NamedPostCheck {
                        authored_start,
                        authored_depth,
                        authored_constant,
                        position,
                    } => {
                        let checkpoint = pending_checkpoints
                            .pop()
                            .expect("named post-check checkpoint");
                        if !input.at_path_member() {
                            continue;
                        }
                        // An application followed by a member cannot be flattened into the
                        // ordinary Generic node: Trait<T>::member and Trait::member<T>
                        // apply different declarations. Reuse the scoped selection syntax.
                        syntax_trees.rewind_appended(checkpoint);
                        let authored = input.with_start_and_state(
                            authored_start,
                            authored_depth,
                            authored_constant,
                        );
                        let Some((selection, rest)) =
                            crate::expressions::postfix::parse_static_name_selection(
                                syntax_trees,
                                authored,
                            )?
                        else {
                            return Err(authored.error_here("expected a scoped type selection"));
                        };
                        let reference = syntax_trees.type_references.insert(
                            TypeReferenceNode::StaticSelection(std::sync::Arc::new(selection)),
                        );
                        input = rest;
                        if position != TypePosition::WithoutDomainSuffix
                            && input.at_contextual("in")
                        {
                            step = Step::DomainSuffix {
                                base_type: reference,
                            };
                            break;
                        }
                        current = reference;
                        continue;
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
                            break;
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
                            if let Step::Unwind(next_current) = next_step {
                                current = next_current;
                                continue;
                            }
                            step = next_step;
                            break;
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
                            break;
                        } else {
                            input = input.take_punctuation(PunctuationKind::Greater, ">")?;
                            let arguments =
                                syntax_trees.type_references.insert_type_reference_handles(
                                    pending_arguments.drain(argument_start..).chain([current]),
                                );
                            let (next_step, next_input) = finish_domain(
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
                            input = next_input;
                            if let Step::Unwind(next_current) = next_step {
                                current = next_current;
                                continue;
                            }
                            step = next_step;
                            break;
                        }
                    }
                }
            },
        }
    }
}
