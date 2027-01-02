// Dispatches top-level and `boundary` declarations, propagates `public`
// visibility, and provides lookahead predicates for item boundaries.

use crate::declarations::namespaces::parse_package_declaration;

use crate::declarations::constants::parse_const_definition;
use crate::declarations::data::{parse_boundary_data_definition, parse_data_family};
use crate::declarations::domains::parse_domain_definition;
use crate::declarations::imports::parse_use_item;
use crate::declarations::machines::{BodyLanguage, parse_machine_or_equation};
use crate::declarations::mathematical_bindings::parse_let_definition;
use crate::declarations::measures::parse_measure_definition;
use crate::declarations::traits::parse_trait_definition;
use crate::expressions::parse::parse_proof_fact_expression_handle;
use crate::token_input::cursor::{Input, ParseResult};
use crate::token_input::delimiters::{BraceRole, closing_angle};
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{Item, MathematicalDefinition};
use tokens::{KeywordKind, PunctuationKind};

pub(crate) enum ParsedDeclaration {
    Item(Item),
    /// A data declaration followed by the declarations nested in it.
    DataFamily(Vec<Item>), // Owner comes first, followed by hoisted nested declarations.
    Mathematical(MathematicalDefinition), // Top-level `let` or `boundary let` mathematical binding.
}

pub(crate) fn starts_following_item(syntax_trees: &mut SyntaxTrees, input: Input<'_, '_>) -> bool {
    use tokens::CompactTokenKind;
    const PUBLIC: u8 = CompactTokenKind::encode_keyword(KeywordKind::Public);
    const MACHINE: u8 = CompactTokenKind::encode_keyword(KeywordKind::Machine);
    const DATA: u8 = CompactTokenKind::encode_keyword(KeywordKind::Data);
    const USE: u8 = CompactTokenKind::encode_keyword(KeywordKind::Use);
    const LET: u8 = CompactTokenKind::encode_keyword(KeywordKind::Let);

    let Some(code) = input.first_compact_kind() else {
        return false;
    };
    match code.0 {
        PUBLIC => starts_following_item(syntax_trees, input.restarted_after_first()),
        MACHINE | DATA | USE | LET => true,
        CompactTokenKind::IDENTIFIER => match input.first_spelling_bytes() {
            Some(b"module" | b"package" | b"const" | b"measure" | b"trait") => {
                input.restarted_after_first().at_name_like() || named_implementation_prefix(input)
            }
            Some(b"domain") => {
                if named_implementation_prefix(input) {
                    return true;
                }
                // `domain` is contextual and can name a variable in a proof fact, so
                // we speculatively parse against a checkpoint and rewind the arenas.
                let checkpoint = syntax_trees.append_checkpoint();
                let complete_fact = parse_proof_fact_expression_handle(syntax_trees, input)
                    .is_ok_and(|(_, rest)| rest.at_punctuation(PunctuationKind::Semicolon));
                let following_item =
                    !complete_fact && parse_declared_item(syntax_trees, input).is_ok();
                syntax_trees.rewind_appended(checkpoint);
                following_item
            }
            Some(b"asm") => {
                input.at_identifier_then_keyword(KeywordKind::Machine)
                    || named_implementation_prefix(input)
            }
            Some(b"boundary") => named_implementation_prefix(input) || starts_boundary_item(input),
            Some(_) => named_implementation_prefix(input),
            None => false,
        },
        _ => false,
    }
}

pub(crate) fn starts_boundary_item(input: Input<'_, '_>) -> bool {
    if !input.at_contextual("boundary") {
        return false;
    }
    matches!(
        input.restarted_after_first().current_word_spelling(),
        Some("machine" | "data" | "let" | "requirement" | "trait")
    )
}

// At a fact boundary only a complete prefix through `satisfies` starts an
// implementation. Angles and semicolons inside operand groups are ordinary
// tokens, but a top-level brace starts a body and ends the search.
pub(crate) fn named_implementation_prefix(input: Input<'_, '_>) -> bool {
    if !input.at_identifier() {
        return false;
    }
    let rest = input.after_raw_prefix(1);
    if !rest.at_punctuation(PunctuationKind::Less) {
        return rest.at_contextual("satisfies");
    }
    let Some(closing) = closing_angle(rest, BraceRole::BodyBoundary) else {
        return false;
    };
    rest.after_raw_prefix(closing + 1)
        .at_contextual("satisfies")
}

fn has_target_machine_prefix_after(rest: Input<'_, '_>) -> bool {
    match rest.current_word_spelling() {
        Some("machine") => true,
        Some("boundary") => rest
            .take_contextual("boundary")
            .is_ok_and(|after| after.at_keyword(KeywordKind::Machine)),
        _ => false,
    }
}

pub(crate) fn starts_machine_declaration(mut input: Input<'_, '_>) -> bool {
    use tokens::CompactTokenKind;
    const PUBLIC: u8 = CompactTokenKind::encode_keyword(KeywordKind::Public);
    const MACHINE: u8 = CompactTokenKind::encode_keyword(KeywordKind::Machine);

    loop {
        let Some(code) = input.first_compact_kind() else {
            return false;
        };
        match code.0 {
            PUBLIC => input = input.restarted_after_first(),
            MACHINE => return true,
            CompactTokenKind::IDENTIFIER => {
                let bytes = input.first_spelling_bytes().unwrap_or_default();
                if bytes.len() == 8 && bytes == b"boundary" {
                    input = input.restarted_after_first();
                } else {
                    return bytes.len() == 3
                        && bytes == b"asm"
                        && input.at_identifier_then_keyword(KeywordKind::Machine);
                }
            }
            _ => return false,
        }
    }
}

pub(crate) fn parse_item<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ParsedDeclaration> {
    use tokens::CompactTokenKind;
    const PUBLIC: u8 = CompactTokenKind::encode_keyword(KeywordKind::Public);
    const LET: u8 = CompactTokenKind::encode_keyword(KeywordKind::Let);
    const DATA: u8 = CompactTokenKind::encode_keyword(KeywordKind::Data);

    match input.first_compact_kind().map(|code| code.0) {
        Some(PUBLIC) => {
            let input = input.after_raw_prefix(1);
            if input.at_keyword(KeywordKind::Public) {
                return Err(input.error_here("duplicate `public` visibility modifier"));
            }
            let (mut declaration, rest) = parse_item(syntax_trees, input)?;
            match &mut declaration {
                // A nested data declaration inherits its owner's visibility.
                ParsedDeclaration::DataFamily(items) => {
                    for item in items {
                        match item {
                            Item::Data(data) => data.is_public = true,
                            Item::TypeAlias(alias) => alias.is_public = true,
                            Item::Conformance(_)
                            | Item::Const(_)
                            | Item::Domain(_)
                            | Item::Measure(_)
                            | Item::Package(_)
                            | Item::Use(_)
                            | Item::Machine(_)
                            | Item::Trait(_) => {
                                unreachable!("a data family holds data and type aliases")
                            }
                        }
                    }
                }
                ParsedDeclaration::Item(item) => match item {
                    Item::Conformance(conformance) => conformance.is_public = true,
                    Item::Const(constant) => constant.declaration.is_public = true,
                    Item::Data(data) => data.is_public = true,
                    Item::TypeAlias(alias) => alias.is_public = true,
                    Item::Domain(domain) => domain.is_public = true,
                    Item::Machine(machine) => machine.is_public = true,
                    Item::Trait(trait_definition) => trait_definition.is_public = true,
                    Item::Measure(_) | Item::Package(_) | Item::Use(_) => {
                        return Err(rest
                            .error_here("`public` is not yet supported on this declaration kind"));
                    }
                },
                ParsedDeclaration::Mathematical(definition) => definition.is_public = true,
            }
            Ok((declaration, rest))
        }
        Some(LET) => {
            let input = input.after_raw_prefix(1);
            let (definition, rest) = parse_let_definition(syntax_trees, input, false)?;
            Ok((ParsedDeclaration::Mathematical(definition), rest))
        }
        Some(DATA) => {
            let input = input.after_raw_prefix(1);
            parse_data_family(syntax_trees, input)
        }
        Some(CompactTokenKind::IDENTIFIER) if input.first_spelling_bytes() == Some(b"boundary") => {
            parse_boundary_item(syntax_trees, input.after_raw_prefix(1))
        }
        Some(code) if code == CompactTokenKind::encode_keyword(KeywordKind::Machine) => {
            parse_top_level_machine(syntax_trees, input.after_raw_prefix(1))
        }
        _ => {
            let (item, rest) = parse_declared_item(syntax_trees, input)?;
            Ok((ParsedDeclaration::Item(item), rest))
        }
    }
}

fn parse_top_level_machine<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ParsedDeclaration> {
    let (declaration, rest) =
        parse_machine_or_equation(syntax_trees, input, BodyLanguage::Omega, false)?;
    if let ParsedDeclaration::Item(Item::Machine(item)) = &declaration {
        if item.service_reach_is_installation_bound {
            return Err(rest.error_here(
                "`reaches <= Bound` is legal only on a top-level bodyless `boundary machine` requirement",
            ));
        }
        if item.admitted_same_stack_bytes != 0 {
            return Err(rest.error_here_with_kind(
                diagnostics::ParseRefusalKind::InvalidClause,
                "`stack N bytes` is allowed only on a `boundary machine` or `boundary trait` requirement",
            ));
        }
        if let Some(span) =
            crate::contracts::effects::callback_delegation_span(syntax_trees, item.contracts)
        {
            return Err(crate::errors::parse_error::ParseError::with_kind(
                diagnostics::ParseRefusalKind::InvalidClause,
                "`from <Callback>` operational delegation is permitted only on a bodyless `boundary machine` or `boundary trait` requirement",
                span,
            ));
        }
        if item.bodyless && !item.satisfies.is_empty() {
            return Err(rest.error_here(
                "a bodyless machine must be declared `boundary machine ...;` and bound with `Build::bind_native` in `build.omg`",
            ));
        }
    }
    Ok((declaration, rest))
}

fn parse_boundary_item<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ParsedDeclaration> {
    match input.current_word_spelling() {
        Some("let") => {
            let input = input.take_keyword(KeywordKind::Let, "let")?;
            let (definition, rest) = parse_let_definition(syntax_trees, input, true)?;
            Ok((ParsedDeclaration::Mathematical(definition), rest))
        }
        Some("requirement") => Err(input.error_here(
            "standalone `boundary requirement` was removed; declare it in a `boundary trait Owner { machine operation(...) reaches ...; }`",
        )),
        Some("data") => {
            let input = input.take_keyword(KeywordKind::Data, "data")?;
            let (item, rest) = parse_boundary_data_definition(syntax_trees, input)?;
            Ok((ParsedDeclaration::Item(Item::Data(item)), rest))
        }
        Some("machine") => {
            let input = input.take_keyword(KeywordKind::Machine, "machine")?;
            let (declaration, rest) =
                parse_machine_or_equation(syntax_trees, input, BodyLanguage::Omega, true)?;
            if let ParsedDeclaration::Item(Item::Machine(item)) = &declaration {
                if item.service_reach_is_installation_bound
                    && (!item.bodyless || !item.satisfies.is_empty())
                {
                    return Err(rest.error_here(
                        "`reaches <= Bound` is legal only on a top-level bodyless `boundary machine` requirement, not on a checked body or realization",
                    ));
                }
                if !item.satisfies.is_empty()
                    && let Some(span) = crate::contracts::effects::callback_delegation_span(
                        syntax_trees,
                        item.contracts,
                    )
                {
                    return Err(crate::errors::parse_error::ParseError::with_kind(
                        diagnostics::ParseRefusalKind::InvalidClause,
                        "`from <Callback>` operational delegation is permitted only on a bodyless `boundary machine` requirement, not a realization",
                        span,
                    ));
                }
            }
            Ok((declaration, rest))
        }
        Some("operator") => Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "standalone `boundary operator` declarations are retired; bind fixed operator tokens on a `boundary machine <token> Name(...)` declaration",
        )),
        _ => {
            let (item, rest) = parse_trait_definition(syntax_trees, input, true)?;
            Ok((ParsedDeclaration::Item(Item::Trait(item)), rest))
        }
    }
}

fn parse_declared_item<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Item> {
    use tokens::CompactTokenKind;
    const USE: u8 = CompactTokenKind::encode_keyword(KeywordKind::Use);
    const MACHINE: u8 = CompactTokenKind::encode_keyword(KeywordKind::Machine);
    const CAPABILITY: u8 = CompactTokenKind::encode_keyword(KeywordKind::Capability);
    const TARGET: u8 = CompactTokenKind::encode_keyword(KeywordKind::Target);
    const LIBRARY: u8 = CompactTokenKind::encode_keyword(KeywordKind::Library);
    const HOST: u8 = CompactTokenKind::encode_keyword(KeywordKind::Host);
    const PLATFORM: u8 = CompactTokenKind::encode_keyword(KeywordKind::Platform);

    if let Some(code) = input.first_compact_kind() {
        match code.0 {
            USE => {
                let input = input.after_raw_prefix(1);
                let (item, rest) = parse_use_item(syntax_trees, input)?;
                return Ok((Item::Use(item), rest));
            }
            MACHINE => {
                let (declaration, rest) =
                    parse_top_level_machine(syntax_trees, input.after_raw_prefix(1))?;
                match declaration {
                    ParsedDeclaration::Item(item) => return Ok((item, rest)),
                    ParsedDeclaration::Mathematical(_) | ParsedDeclaration::DataFamily(_) => {
                        return Err(input.error_here("expected a machine item"));
                    }
                }
            }
            CAPABILITY => {
                return Err(input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
                    "`capability` declarations were removed; declare a `boundary trait` and bind native targets with `Build::bind_native` in `build.omg`",
                ));
            }
            TARGET => {
                return Err(input.error_here(
                    "`target` declarations were removed; pass the target to the compiler invocation instead",
                ));
            }
            LIBRARY => {
                return Err(input.error_here(
                    "`library \"...\" { entry ... }` was removed; declare a `boundary trait` and bind it with `Build::bind_native` returning `ForeignBinding::DllImport { ... }`",
                ));
            }
            HOST => {
                return Err(input.error_here(
                    "`provides` declarations (including `host ... provides`) are removed; use a `satisfies` adapter or `Build::bind_native` in `build.omg`",
                ));
            }
            PLATFORM => {
                return Err(input.error_here(
                    "`platform` blocks were removed; declare host operations in a `boundary trait` with per-method `reaches` clauses",
                ));
            }
            CompactTokenKind::IDENTIFIER => {
                let bytes = input.first_spelling_bytes().unwrap_or_default();
                match (bytes.len(), bytes.first().copied()) {
                    (3, Some(b'a')) if bytes == b"abi" => {
                        return Err(input.error_here(
                            "`abi \"...\"` was removed; declare an exported `boundary machine ...` and let its satisfied requirement select the calling convention",
                        ));
                    }
                    (3, Some(b'a'))
                        if bytes == b"asm"
                            && input.at_identifier_then_keyword(KeywordKind::Machine) =>
                    {
                        let input = input.after_raw_prefix(1).after_raw_prefix(1);
                        let (declaration, rest) = parse_machine_or_equation(
                            syntax_trees,
                            input,
                            BodyLanguage::Assembly,
                            false,
                        )?;
                        let ParsedDeclaration::Item(item) = declaration else {
                            return Err(input.error_here("expected an `asm machine` declaration"));
                        };
                        return Ok((item, rest));
                    }
                    (5, Some(b'c')) if bytes == b"const" => {
                        let input = input.after_raw_prefix(1);
                        let (item, rest) = parse_const_definition(syntax_trees, input)?;
                        return Ok((Item::Const(item.into()), rest));
                    }
                    (5, Some(b't')) if bytes == b"trait" => {
                        let (item, rest) = parse_trait_definition(syntax_trees, input, false)?;
                        return Ok((Item::Trait(item), rest));
                    }
                    (6, Some(b'd')) if bytes == b"domain" => {
                        let input = input.after_raw_prefix(1);
                        let (item, rest) = parse_domain_definition(syntax_trees, input)?;
                        return Ok((Item::Domain(item), rest));
                    }
                    (7, Some(b'p')) if bytes == b"package" => {
                        let input = input.after_raw_prefix(1);
                        let (item, rest) = parse_package_declaration(syntax_trees, input)?;
                        return Ok((Item::Package(item), rest));
                    }
                    (7, Some(b'm')) if bytes == b"measure" => {
                        let input = input.after_raw_prefix(1);
                        let (item, rest) = parse_measure_definition(syntax_trees, input)?;
                        return Ok((Item::Measure(item), rest));
                    }
                    (8, Some(b'o')) if bytes == b"operator" => {
                        return Err(input.error_here_with_kind(
                            diagnostics::ParseRefusalKind::RetiredSyntax,
                            "standalone `operator` declarations are retired; bind fixed operator tokens on a `machine <token> Name(...)` declaration",
                        ));
                    }
                    (9, Some(b'i')) if bytes == b"invariant" => {
                        return Err(input.error_here(
                            "`invariant` declarations were removed; put value invariants in a default domain and behavioral facts in contracts",
                        ));
                    }
                    _ => return parse_named_declaration(syntax_trees, input),
                }
            }
            _ => return parse_declaration_tail(input),
        }
    }
    parse_declaration_tail(input)
}

fn parse_named_declaration<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Item> {
    if input.at_identifier_then_contextual("provides") {
        return Err(input.error_here(
            "`provides` declarations are removed; use a `satisfies` adapter or `Build::bind_native` in `build.omg`",
        ));
    }
    {
        let (alias, rest) = input.take_identifier()?;
        if has_target_machine_prefix_after(rest) {
            return Err(input.error_here_with_kind(
                diagnostics::ParseRefusalKind::RetiredSyntax,
                "target-prefixed machine declarations are retired; declare ordinary named implementations and select them per target in `build.omg` with `Build::select_provider`",
            ));
        }
        // Here the declaration is committed. Let parse_conformance read
        // the parameters once and diagnose a missing or misplaced clause.
        if rest.at_punctuation(PunctuationKind::Less)
            || rest.at_punctuation(PunctuationKind::Colon)
            || rest.at_contextual("satisfies")
        {
            return crate::declarations::conformances::parse_conformance(syntax_trees, alias, rest);
        }
    }

    parse_declaration_tail(input)
}

fn parse_declaration_tail<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Item> {
    if input.at_contextual("satisfies") {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "the subjectless `satisfies Trait as Name { ... }` conformance header is retired; write `Name satisfies Trait { ... }`",
        ));
    }

    if input.at_contextual_then_name("module") {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "`module` headers are not valid; the source directory relative to its package root defines its namespace",
        ));
    }

    Err(input.expected_one_of_here(&[
        "`use`",
        "`data`",
        "`domain`",
        "`machine`",
        "`let`",
        "`measure`",
        "`package`",
        "`public`",
        "`trait`",
        "`boundary let`",
        "`boundary data`",
        "`boundary trait`",
    ]))
}
