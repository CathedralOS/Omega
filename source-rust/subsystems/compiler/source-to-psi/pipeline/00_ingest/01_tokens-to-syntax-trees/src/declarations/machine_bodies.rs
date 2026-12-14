use crate::declarations::items::{ParsedDeclaration, parse_item, starts_machine_declaration};
use crate::statements::sequence::parse_statements;
use crate::token_input::cursor::{Input, ParseResult};
use crate::token_input::delimiters::{LEFT_PAREN, RIGHT_PAREN};
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{Item, MachineBody};
use tokens::{KeywordKind, PunctuationKind};

pub(crate) fn parse_body<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    requires_result: bool,
) -> ParseResult<'tokens, 'source, Option<MachineBody>> {
    if input.at_punctuation(PunctuationKind::Semicolon) {
        return Ok((
            None,
            input.take_punctuation(PunctuationKind::Semicolon, ";")?,
        ));
    }
    input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
    let (statements, mut input) = parse_statements(syntax_trees, input, requires_result)?;
    let mut children = Vec::new();

    while !input.at_punctuation(PunctuationKind::RightBrace) {
        if starts_machine_declaration(input) {
            let declaration_start = input;
            let (declaration, rest) = parse_item(syntax_trees, input)?;
            let ParsedDeclaration::Item(Item::Machine(machine)) = declaration else {
                return Err(declaration_start.error_here("expected a nested machine declaration"));
            };
            if machine.is_public {
                return Err(declaration_start.error_here(
                    "nested machines are lexical declarations and cannot be package-exported",
                ));
            }
            children.push(Item::Machine(machine));
            input = rest;
            continue;
        }
        if starts_state_member(input) {
            return Err(input.error_here_with_kind(
                diagnostics::ParseRefusalKind::RetiredSyntax,
                "nested `state` declarations are retired; declare a nested `machine` with its own signature and contract",
            ));
        }
        if !children.is_empty() {
            return Err(
                input.error_here("executable statements cannot follow nested machine declarations")
            );
        }
        if starts_retired_entry_member(input)
            || (input.at_keyword(KeywordKind::Public)
                && input
                    .take_keyword(KeywordKind::Public, "public")?
                    .at_contextual("entry"))
        {
            return Err(input.error_here(
                "nested `entry` blocks were removed; put the signature on `machine` (or `public machine`) and statements directly in its body",
            ));
        }

        if starts_retired_invariant_member(input) {
            return Err(input.error_here(
                "machine `invariant` members were removed; use `requires` for state entry facts and `ensures` for result facts",
            ));
        }
        return Err(input.expected_one_of_here(&["nested `machine` declaration", "`}`"]));
    }

    input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
    let mut nested_machines = arena::HandleSpan::empty();
    for child in children {
        nested_machines.push_contiguous(syntax_trees.items.append_item(child));
    }
    Ok((
        Some(MachineBody {
            assembly_target_requirement: Default::default(),
            statements,
            nested_machines,
        }),
        input,
    ))
}

pub(crate) fn starts_machine_member(input: Input<'_, '_>) -> bool {
    if input.first_punctuation() == Some(PunctuationKind::RightBrace) {
        return true;
    }
    match input.current_word_spelling() {
        Some("public" | "machine") => true,
        Some("boundary") => starts_machine_declaration(input),
        Some("entry") => starts_retired_entry_member(input),
        Some("state") => starts_state_member(input),
        Some("invariant") => starts_retired_invariant_member(input),
        _ => false,
    }
}

fn starts_retired_entry_member(input: Input<'_, '_>) -> bool {
    if !input.at_contextual("entry") {
        return false;
    }
    let after_name = input.restarted_after_first();
    if after_name.at_name_like() {
        return true;
    }
    let [LEFT_PAREN, body @ ..] = after_name.compact_kinds() else {
        return false;
    };
    // An ordinary entry(...) call is a statement. Inspect only the first
    // semantic token after the matching close, counting trivia in the offset.
    let mut depth = 0usize;
    for (offset, &kind) in body.iter().enumerate() {
        match kind {
            LEFT_PAREN => depth += 1,
            RIGHT_PAREN if depth == 0 => {
                let tail = after_name.restarted_from(offset + 2);
                return matches!(
                    tail.first_punctuation(),
                    Some(PunctuationKind::LeftBrace | PunctuationKind::Arrow)
                ) || matches!(
                    tail.current_word_spelling(),
                    Some("requires" | "ensures" | "crashes" | "reaches" | "blocks" | "suspends")
                );
            }
            RIGHT_PAREN => depth -= 1,
            _ => {}
        }
    }
    false
}

fn starts_retired_invariant_member(input: Input<'_, '_>) -> bool {
    if !input.at_contextual("invariant") {
        return false;
    }

    let after_keyword = input.restarted_after_first();
    if !after_keyword.at_name_like() {
        return false;
    }

    after_keyword
        .restarted_after_first()
        .at_punctuation(PunctuationKind::LeftBrace)
}

fn starts_state_member(input: Input<'_, '_>) -> bool {
    if !input.at_keyword(KeywordKind::State) {
        return false;
    }

    input.restarted_after_first().at_name_like()
}
