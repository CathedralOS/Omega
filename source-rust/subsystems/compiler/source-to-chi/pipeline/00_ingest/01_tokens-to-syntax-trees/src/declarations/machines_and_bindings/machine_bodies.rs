// Parses machine bodies (`{ statements; nested machines }`) and diagnoses
// retired `state`, `entry`, and `invariant` member syntax.

use crate::declarations::items::{ParsedDeclaration, parse_item, starts_machine_declaration};
use crate::statements::sequence::parse_statements;
use crate::token_input::cursor::{Input, ParseResult};
use crate::token_input::delimiters::closing_parenthesis;
use arena::HandleSpan;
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
    if input.skip_bodies()
        && let Some(closing) = crate::token_input::delimiters::closing_brace(input)
    {
        let rest = input.restarted_from(closing + 1);
        return Ok((
            Some(MachineBody {
                assembly_target_requirement: Default::default(),
                assembly_verbatim: false,
                statements: HandleSpan::empty(),
                nested_machines: HandleSpan::empty(),
            }),
            rest,
        ));
    }
    let outer_call_depth = input.call_depth();
    input = input
        .take_punctuation(PunctuationKind::LeftBrace, "{")?
        .deepen_call()?;
    let (statements, input) = parse_statements(syntax_trees, input, requires_result)?;
    // Ordinary machines, nested machines and trait defaults all enter here.
    // Check each body once, before publishing it to any parser client.
    let mut first = None;
    syntax_trees::dispatch::audit_body(
        syntax_trees,
        syntax_trees.items.statements(statements),
        |issue| {
            if first.is_none_or(|earlier: syntax_trees::dispatch::Violation| {
                issue.span.span.start < earlier.span.span.start
            }) {
                first = Some(issue);
            }
        },
    );
    if let Some(issue) = first {
        return Err(crate::ParseError::dispatch_issue(issue));
    }
    let (nested_machines, input) = if input.at_punctuation(PunctuationKind::RightBrace) {
        (HandleSpan::empty(), input)
    } else {
        parse_children(syntax_trees, input)?
    };
    let input = input
        .take_punctuation(PunctuationKind::RightBrace, "}")?
        .with_call_depth(outer_call_depth);
    Ok((
        Some(MachineBody {
            assembly_target_requirement: Default::default(),
            assembly_verbatim: false,
            statements,
            nested_machines,
        }),
        input,
    ))
}

fn parse_children<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<Item>> {
    // Reuse the file-level scratch stack so multiple sibling nested machines
    // can be buffered while each child's descendants publish, then drained in
    // one contiguous `HandleSpan` at `}`.
    let standalone;
    let pending = match input.file {
        Some(file) => &file.pending_machines,
        None => {
            standalone = std::cell::RefCell::default();
            &standalone
        }
    };
    let mut sibling_count = 0;
    loop {
        if starts_machine_declaration(input) {
            let declaration_start = input;
            let (declaration, rest) = parse_item(syntax_trees, input)?;
            let machine = match declaration {
                ParsedDeclaration::Item(Item::Machine(machine)) => machine,
                ParsedDeclaration::Mathematical(_) => {
                    return Err(declaration_start.error_here(
                        "transparent machine equations (`machine ... = ...;`) are package/module-scope declarations and cannot be nested inside a machine body",
                    ));
                }
                ParsedDeclaration::Item(_) | ParsedDeclaration::DataFamily(_) => {
                    return Err(
                        declaration_start.error_here("expected a nested machine declaration")
                    );
                }
            };
            if machine.is_public {
                return Err(declaration_start.error_here(
                    "nested machines are lexical declarations and cannot be package-exported",
                ));
            }
            input = rest;
            // Descendants publish first. Only earlier siblings need to wait
            // for a later child's body, so a single child needs no buffer.
            if input.at_punctuation(PunctuationKind::RightBrace) {
                let mut nested_machines = HandleSpan::empty();
                if sibling_count != 0 {
                    let mut siblings = pending.borrow_mut();
                    let first = siblings.len() - sibling_count;
                    for sibling in siblings.drain(first..) {
                        nested_machines.push_contiguous(
                            syntax_trees.items.append_item(Item::Machine(sibling)),
                        );
                    }
                }
                nested_machines
                    .push_contiguous(syntax_trees.items.append_item(Item::Machine(machine)));
                return Ok((nested_machines, input));
            }
            pending.borrow_mut().push(machine);
            sibling_count += 1;
            continue;
        }
        if starts_state_member(input) {
            return Err(input.error_here_with_kind(
                diagnostics::ParseRefusalKind::RetiredSyntax,
                "nested `state` declarations are retired; declare a nested `machine` with its own signature and contract",
            ));
        }
        if sibling_count != 0 {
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
}

pub(crate) fn starts_machine_member(input: Input<'_, '_>) -> bool {
    use tokens::CompactTokenKind;
    const RIGHT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightBrace);
    const PUBLIC: u8 = CompactTokenKind::encode_keyword(KeywordKind::Public);
    const MACHINE: u8 = CompactTokenKind::encode_keyword(KeywordKind::Machine);
    const STATE: u8 = CompactTokenKind::encode_keyword(KeywordKind::State);

    let Some(code) = input.first_compact_kind() else {
        return false;
    };
    match code.0 {
        RIGHT_BRACE | PUBLIC | MACHINE => true,
        STATE => starts_state_member(input),
        CompactTokenKind::IDENTIFIER => {
            let bytes = input.first_spelling_bytes().unwrap_or_default();
            match (bytes.len(), bytes.first().copied()) {
                (8, Some(b'b')) if bytes == b"boundary" => starts_machine_declaration(input),
                (3, Some(b'a')) if bytes == b"asm" => starts_machine_declaration(input),
                (5, Some(b'e')) if bytes == b"entry" => starts_retired_entry_member(input),
                (9, Some(b'i')) if bytes == b"invariant" => starts_retired_invariant_member(input),
                _ => false,
            }
        }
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
    let Some(closing) = closing_parenthesis(after_name) else {
        return false;
    };
    // An ordinary entry(...) call is a statement unless a signature or body follows.
    let tail = after_name.restarted_from(closing + 1);
    matches!(
        tail.first_punctuation(),
        Some(PunctuationKind::LeftBrace | PunctuationKind::Arrow)
    ) || matches!(
        tail.current_word_spelling(),
        Some("requires" | "ensures" | "crashes" | "reaches" | "blocks" | "suspends")
    )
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
