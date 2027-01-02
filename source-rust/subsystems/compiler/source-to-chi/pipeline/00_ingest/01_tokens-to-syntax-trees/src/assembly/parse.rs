// Parses authored `asm machine` bodies, nested `asm machine` blocks, assembly contracts
// (`requires`, `ensures`, `terminates by`, `registers`), and instructions into flat preorder
// `AuthoredAssemblyBlock` tables; target instruction validity is checked during preparation.

use crate::expressions::parse::{
    parse_expression_handle, parse_expression_handle_without_struct_literals,
};
use crate::token_input::cursor::{Input, ParseResult};
use crate::transitions::targets::parse_transition_block_target_handle;
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::identifier::Identifier;
use syntax_trees::statement::{
    AssemblyFactKind, AssemblyInstruction, AssemblyOperands, AuthoredAssembly,
    AuthoredAssemblyBlock, StatementNode,
};
use tokens::{KeywordKind, PunctuationKind};

pub(crate) fn parse_machine_body<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    start: Input<'tokens, 'source>,
    header_verbatim: bool,
) -> ParseResult<'tokens, 'source, syntax_trees::item::MachineBody> {
    if start.skip_bodies()
        && let Some(brace_offset) = crate::token_input::delimiters::find_top_level_punctuation(
            start,
            PunctuationKind::LeftBrace,
        )
    {
        let at_brace = start.restarted_from(brace_offset);
        if let Some(closing) = crate::token_input::delimiters::closing_brace(at_brace) {
            let rest = at_brace.restarted_from(closing + 1);
            return Ok((
                syntax_trees::item::MachineBody {
                    assembly_target_requirement: Default::default(),
                    assembly_verbatim: header_verbatim,
                    statements: HandleSpan::empty(),
                    nested_machines: HandleSpan::empty(),
                },
                rest,
            ));
        }
    }
    // Contracts and instructions append operands and targets before the
    // closing brace. Only a complete graph can retain those rows.
    let checkpoint = syntax.append_checkpoint();
    let (graph, rest) = parse_graph(syntax, start, header_verbatim).inspect_err(|_| {
        syntax.rewind_appended(checkpoint);
    })?;
    let assembly_verbatim = graph.verbatim;
    let graph_handle = syntax.statements.insert_authored_assembly(graph);
    let statement = syntax
        .statements
        .insert(StatementNode::AuthoredAssembly(graph_handle));
    let handle = syntax.items.append_statement_handle(statement);
    Ok((
        syntax_trees::item::MachineBody {
            assembly_target_requirement: Default::default(),
            assembly_verbatim,
            statements: HandleSpan::from_parts(handle, 1),
            nested_machines: HandleSpan::empty(),
        },
        rest,
    ))
}

fn parse_graph<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    start: Input<'tokens, 'source>,
    header_verbatim: bool,
) -> ParseResult<'tokens, 'source, AuthoredAssembly> {
    let (contract, input) = parse_asm_contract(syntax, start, true, header_verbatim)?;
    refuse_root_ranking(&contract, start)?;
    let mut blocks = Vec::new();
    let rest = parse_machine_block(syntax, input, &mut blocks, None, None, Default::default())?;
    Ok((
        AuthoredAssembly {
            source_span: start.source_span_until(rest),
            verbatim: contract.verbatim,
            requires: contract.requires.into(),
            ensures: contract.ensures.into(),
            registers: contract.registers.into(),
            blocks: blocks.into(),
        },
        rest,
    ))
}

/// The flat block list is in lexical preorder. Local declarations belong to the
/// assembly graph and never enter the enclosing Omega machine declaration table.
fn parse_machine_block<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    blocks: &mut Vec<AuthoredAssemblyBlock>,
    parent: Option<u32>,
    label: Option<Identifier>,
    contract: ParsedAsmContract,
) -> Result<Input<'tokens, 'source>, crate::errors::parse_error::ParseError> {
    let mut input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
    let index = u32::try_from(blocks.len()).map_err(|_| {
        input.error_here_with_kind(
            diagnostics::ParseRefusalKind::InvalidAssembly,
            "assembly block count exceeds u32",
        )
    })?;
    let mut instructions = Vec::new();
    let mut adjacent = None;
    while !input.at_punctuation(PunctuationKind::RightBrace) && !input.at_contextual("asm") {
        if input.at_contextual("transition") {
            let rest = input
                .take_contextual("transition")?
                .take_punctuation(PunctuationKind::Arrow, "->")?;
            let (target, rest) = rest.take_identifier()?;
            adjacent = Some(target);
            input = rest.take_punctuation(PunctuationKind::Semicolon, ";")?;
            break;
        }
        if input.at_keyword(KeywordKind::Machine) {
            return Err(input.error_here_with_kind(
                diagnostics::ParseRefusalKind::InvalidAssembly,
                "a local assembly block must be declared with `asm machine`",
            ));
        }
        if assembly_label_starts(input) {
            return Err(input.error_here_with_kind(
                diagnostics::ParseRefusalKind::InvalidAssembly,
                "declare an assembly block with `asm machine` and transfer to it explicitly",
            ));
        }
        let (instruction, rest) = parse_instruction(syntax, input)?;
        instructions.push(instruction);
        input = rest;
    }
    blocks.push(AuthoredAssemblyBlock {
        parent,
        label,
        adjacent,
        requires: contract.requires.into(),
        ensures: contract.ensures.into(),
        ranking: contract.ranking,
        instructions: instructions.into(),
    });
    while input.at_contextual("asm") {
        let rest = input
            .take_contextual("asm")?
            .take_keyword(KeywordKind::Machine, "machine")?;
        let (name, rest) = rest.take_identifier()?;
        let (contract, rest) = parse_asm_contract(syntax, rest, false, false)?;
        input = parse_machine_block(syntax, rest, blocks, Some(index), Some(name), contract)?;
    }
    input.take_punctuation(PunctuationKind::RightBrace, "}")
}

fn parse_instruction<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, AssemblyInstruction> {
    let site = input;
    let (mnemonic, rest) = parse_asm_mnemonic(syntax, input)?;
    input = rest;
    if let Some(qualifiers) = site.file_qualifiers()
        && language_core::sealed_intrinsics::PackedIntegerPrimitive::from_mnemonic(
            mnemonic.as_str(syntax),
        )
        .is_some()
    {
        qualifiers.record_packed_instruction(mnemonic.source_span());
    }
    // A jump to a state accepts the same call/acknowledgement syntax as a transition.
    // A single bare identifier remains an ordinary operand for local label resolution.
    let is_transfer = matches!(mnemonic.as_str(syntax), "jmp" | "b");
    let operands = if is_transfer
        && !instruction_end(input)
        && !(input.at_name_like() && instruction_end(input.restarted_after_first()))
    {
        let (target, rest) = parse_transition_block_target_handle(syntax, input)?;
        input = rest;
        AssemblyOperands::Transition(target)
    } else {
        let mut operands = Vec::new();
        if !instruction_end(input) {
            loop {
                // Allow optional AArch64 `#` immediate prefix directly before an integer literal
                // (e.g., `msr DIT, #1`, `add w0, w0, #42`).
                let operand_input = if input.at_punctuation(PunctuationKind::Hash) {
                    let after_hash = input.restarted_after_first();
                    if after_hash.current_integer("integer literal").is_ok() {
                        after_hash
                    } else {
                        input
                    }
                } else {
                    input
                };
                let (operand, rest) = parse_expression_handle(syntax, operand_input)?;
                operands.push(operand);
                input = rest;
                if !input.at_punctuation(PunctuationKind::Comma) {
                    break;
                }
                input = input.take_punctuation(PunctuationKind::Comma, ",")?;
            }
        }
        AssemblyOperands::Expressions(operands.into())
    };
    let instruction = AssemblyInstruction {
        mnemonic,
        operands,
        source_span: site.source_span_until(input),
    };
    if input.at_punctuation(PunctuationKind::Semicolon) {
        input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
    } else if !input.at_punctuation(PunctuationKind::RightBrace) {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::InvalidAssembly,
            "multiple asm instructions must be separated by `;`",
        ));
    }
    Ok((instruction, input))
}

fn instruction_end(input: Input<'_, '_>) -> bool {
    matches!(
        input.first_punctuation(),
        Some(PunctuationKind::Semicolon | PunctuationKind::RightBrace)
    )
}

fn assembly_label_starts(input: Input<'_, '_>) -> bool {
    if !input.at_name_like() {
        return false;
    }
    let rest = input.restarted_after_first();
    rest.at_punctuation(PunctuationKind::Colon)
        || matches!(rest.current_word_spelling(), Some("requires" | "ensures"))
}

/// Only a nested `asm machine` block is a loop head that can rank itself.
/// The root of an `asm` statement or machine body is entered once.
fn refuse_root_ranking(
    contract: &ParsedAsmContract,
    site: Input<'_, '_>,
) -> Result<(), crate::errors::parse_error::ParseError> {
    if contract.ranking.is_some() {
        return Err(site.error_here_with_kind(
            diagnostics::ParseRefusalKind::InvalidAssembly,
            "put `terminates by` on the cyclic nested `asm machine` block that the loop returns to",
        ));
    }
    Ok(())
}

#[derive(Default)]
struct ParsedAsmContract {
    verbatim: bool,
    requires: Vec<ExpressionHandle>,
    ensures: Vec<ExpressionHandle>,
    registers: Vec<(Identifier, ExpressionHandle)>, // Only permitted on an independently entered root `asm machine`.
    ranking: Option<ExpressionHandle>, // Only permitted on a cyclic nested `asm machine` block (`refuse_root_ranking` enforces this).
}

fn parse_asm_contract<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    allow_registers: bool,
    initial_verbatim: bool,
) -> ParseResult<'tokens, 'source, ParsedAsmContract> {
    let mut input = input;
    let mut contract = ParsedAsmContract {
        verbatim: initial_verbatim,
        ..Default::default()
    };

    while !input.at_punctuation(PunctuationKind::LeftBrace) {
        match input.current_word_spelling() {
            Some("verbatim") if !input.clause_word_is_an_operand() => {
                if !allow_registers {
                    return Err(input.error_here_with_kind(
                        diagnostics::ParseRefusalKind::InvalidAssembly,
                        "`verbatim` is valid only on an independently entered `asm machine` declaration",
                    ));
                }
                if contract.verbatim {
                    return Err(input.error_here_with_kind(
                        diagnostics::ParseRefusalKind::InvalidAssembly,
                        "duplicate `verbatim` assembly clause",
                    ));
                }
                contract.verbatim = true;
                input = input.take_contextual("verbatim")?;
                if input.at_punctuation(PunctuationKind::Semicolon) {
                    input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
                }
                continue;
            }
            Some(clause_word @ ("requires" | "ensures")) => {
                let kind = if clause_word == "requires" {
                    AssemblyFactKind::Requires
                } else {
                    AssemblyFactKind::Ensures
                };
                input = input.take_contextual(clause_word)?;
                let (expression, rest) =
                    parse_expression_handle_without_struct_literals(syntax_trees, input)?;
                match kind {
                    AssemblyFactKind::Requires => contract.requires.push(expression),
                    AssemblyFactKind::Ensures => contract.ensures.push(expression),
                }
                input = rest;
                if input.at_punctuation(PunctuationKind::Semicolon) {
                    input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
                }
                continue;
            }
            // assembly.md, "Contracts and clobbers": a cyclic `asm machine`
            // block ranks its own loop with `terminates by <register> -> View`,
            // where its registers are in scope. Assembly ranks are natural
            // numbers that fall on every backedge, so `Nat::Descending` is the
            // one view a register measure takes here.
            Some("terminates") => {
                let after_terminates_keyword = input.take_contextual("terminates")?;
                if !after_terminates_keyword.at_contextual("by") {
                    return Err(after_terminates_keyword.error_here_with_kind(
                        diagnostics::ParseRefusalKind::InvalidAssembly,
                        "an `asm machine` block ranks its loop with `terminates by <register> -> |nat|::Nat::Descending`",
                    ));
                }
                if contract.ranking.is_some() {
                    return Err(input.error_here_with_kind(
                        diagnostics::ParseRefusalKind::InvalidAssembly,
                        "an asm machine may declare `terminates by` only once",
                    ));
                }
                let (subject, rest) = parse_expression_handle_without_struct_literals(
                    syntax_trees,
                    after_terminates_keyword.take_contextual("by")?,
                )?;
                let view_site = rest;
                let rest = rest.take_punctuation(PunctuationKind::Arrow, "->")?;
                let (view, rest) =
                    crate::token_input::cursor::parse_path_handle_span(rest, |member| {
                        syntax_trees.items.append_identifier_path_member(member)
                    })?;
                let members = syntax_trees.items.identifier_path_members(view);
                // A file-qualified head reads `|nat|::Nat` as one member.
                let descending = matches!(members, [order, view]
                    if order.locator(syntax_trees).is_some_and(|path| path.declaration == "Nat")
                    && view.as_str(syntax_trees) == "Descending");
                if !descending {
                    return Err(view_site.error_here_with_kind(
                        diagnostics::ParseRefusalKind::InvalidAssembly,
                        "an assembly loop rank uses the view `|nat|::Nat::Descending`",
                    ));
                }
                contract.ranking = Some(subject);
                input = rest;
                if input.at_punctuation(PunctuationKind::Semicolon) {
                    input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
                }
                continue;
            }
            Some("registers") => {
                if !allow_registers {
                    return Err(input.error_here_with_kind(
                        diagnostics::ParseRefusalKind::InvalidAssembly,
                        "assembly `registers` initialization is only permitted on an independently entered `asm machine`",
                    ));
                }
                if !contract.registers.is_empty() {
                    return Err(input.error_here_with_kind(
                        diagnostics::ParseRefusalKind::InvalidAssembly,
                        "an asm machine may declare `registers` only once",
                    ));
                }
                input = input.take_contextual("registers")?;
                loop {
                    let (register, rest) = input.take_identifier()?;
                    let rest = rest.take_punctuation(PunctuationKind::Equal, "=")?;
                    let (expression, rest) =
                        parse_expression_handle_without_struct_literals(syntax_trees, rest)?;
                    contract.registers.push((register, expression));
                    input = rest;
                    if !input.at_punctuation(PunctuationKind::Comma) {
                        break;
                    }
                    input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                }
                if input.at_punctuation(PunctuationKind::Semicolon) {
                    input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
                }
                continue;
            }
            Some("clobbers") => {
                return Err(input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
                    "assembly clobbers are inferred from the instructions and register bindings; remove the `clobbers` clause",
                ));
            }
            _ => {
                return Err(input.expected_one_of_here(if allow_registers {
                    &[
                        "`registers <reg> = <expr>`",
                        "`verbatim`",
                        "`requires`",
                        "`ensures`",
                        "`terminates by`",
                        "`{`",
                    ]
                } else {
                    &["`requires`", "`ensures`", "`terminates by`", "`{`"]
                }));
            }
        }
    }

    Ok((contract, input))
}

fn parse_asm_mnemonic<'tokens, 'source>(
    trees: &SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Identifier> {
    let (mnemonic, rest) = input.take_identifier()?;
    if rest.at_punctuation(PunctuationKind::Dot) {
        let rest = rest.take_punctuation(PunctuationKind::Dot, ".")?;
        let (condition, rest) = rest.take_identifier()?;
        return Ok((
            Identifier::new(
                format!("{}.{}", mnemonic.as_str(trees), condition.as_str(trees)),
                input.source_span_until(rest),
            ),
            rest,
        ));
    }
    Ok((mnemonic, rest))
}
