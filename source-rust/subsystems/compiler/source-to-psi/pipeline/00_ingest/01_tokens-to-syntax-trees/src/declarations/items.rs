// Dispatches top-level and `boundary` declarations, propagates `public`
// visibility, and provides lookahead predicates for item boundaries.

use crate::declarations::namespaces::parse_package_declaration;

use crate::declarations::capabilities::parse_capability_definition;
use crate::declarations::constants::parse_const_definition;
use crate::declarations::data::{parse_boundary_data_definition, parse_data_family};
use crate::declarations::domains::parse_domain_definition;
use crate::declarations::imports::parse_use_item;
use crate::declarations::machines::{BodyLanguage, parse_machine};
use crate::declarations::mathematical_bindings::parse_let_definition;
use crate::declarations::measures::parse_measure_definition;
use crate::declarations::propositions::parse_proposition_definition;
use crate::declarations::traits::parse_trait_definition;
use crate::expressions::parse::parse_proof_fact_expression_handle;
use crate::token_input::cursor::{Input, ParseResult};
use crate::token_input::delimiters::{
    LEFT_BRACE, LEFT_BRACKET, LEFT_PAREN, RIGHT_BRACE, RIGHT_BRACKET, RIGHT_PAREN,
};
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{Item, MathematicalDefinition};
use tokens::{CompactTokenKind, KeywordKind, PunctuationKind};

pub(crate) enum ParsedDeclaration {
    Item(Item),
    /// A data declaration followed by the declarations nested in it.
    DataFamily(Vec<Item>), // Owner comes first, followed by hoisted nested declarations.
    Mathematical(MathematicalDefinition), // Top-level `let` or `boundary let` mathematical binding.
}

pub(crate) fn starts_following_item(syntax_trees: &mut SyntaxTrees, input: Input<'_, '_>) -> bool {
    match input.current_word_spelling() {
        Some("public") => starts_following_item(syntax_trees, input.restarted_after_first()),
        Some("machine" | "data" | "use" | "let" | "capability") => true,
        Some("module" | "package" | "const" | "proposition" | "measure" | "trait") => {
            input.restarted_after_first().at_name_like() || named_implementation_prefix(input)
        }
        Some("domain") => {
            if named_implementation_prefix(input) {
                return true;
            }
            // `domain` is contextual and can name a variable in a proof fact, so
            // we speculatively parse against a checkpoint and rewind the arenas.
            let checkpoint = syntax_trees.append_checkpoint();
            let complete_fact = parse_proof_fact_expression_handle(syntax_trees, input)
                .is_ok_and(|(_, rest)| rest.at_punctuation(PunctuationKind::Semicolon));
            let following_item = !complete_fact && parse_declared_item(syntax_trees, input).is_ok();
            syntax_trees.rewind_appended(checkpoint);
            following_item
        }
        Some("boundary") => named_implementation_prefix(input) || starts_boundary_item(input),
        Some(_) => named_implementation_prefix(input),
        None => false,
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
    const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
    const GREATER: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Greater);
    const SEMICOLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Semicolon);

    if !input.at_identifier() {
        return false;
    }
    let rest = input.after_raw_prefix(1);
    let [LESS, parameters @ ..] = rest.compact_kinds() else {
        return rest.at_contextual("satisfies");
    };
    let mut angle_depth = 1usize;
    let mut operand_depth = 0usize;
    for (offset, &code) in parameters.iter().enumerate() {
        match code {
            LEFT_PAREN | LEFT_BRACKET => operand_depth += 1,
            RIGHT_PAREN | RIGHT_BRACKET if operand_depth == 0 => return false,
            RIGHT_PAREN | RIGHT_BRACKET => operand_depth -= 1,
            _ if operand_depth != 0 => continue,
            LESS => angle_depth += 1,
            GREATER if angle_depth == 1 => {
                // Include the opening angle and this closer in the raw count.
                return rest.after_raw_prefix(offset + 2).at_contextual("satisfies");
            }
            GREATER => angle_depth -= 1,
            SEMICOLON | LEFT_BRACE | RIGHT_BRACE => return false,
            _ => {}
        }
    }
    false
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
    while matches!(input.current_word_spelling(), Some("public" | "boundary")) {
        input = input.restarted_after_first();
    }
    input.at_keyword(KeywordKind::Machine)
        || (input.at_contextual("asm") && input.at_identifier_then_contextual("machine"))
}

pub(crate) fn parse_item<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ParsedDeclaration> {
    match input.current_word_spelling() {
        Some("public") => {
            let input = input.take_keyword(KeywordKind::Public, "public")?;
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
                            Item::Capability(_)
                            | Item::Conformance(_)
                            | Item::Const(_)
                            | Item::Domain(_)
                            | Item::Measure(_)
                            | Item::Package(_)
                            | Item::Proposition(_)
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
                    Item::Proposition(proposition) => proposition.is_public = true,
                    Item::Trait(trait_definition) => trait_definition.is_public = true,
                    Item::Capability(_) | Item::Measure(_) | Item::Package(_) | Item::Use(_) => {
                        return Err(rest
                            .error_here("`public` is not yet supported on this declaration kind"));
                    }
                },
                ParsedDeclaration::Mathematical(definition) => definition.is_public = true,
            }
            return Ok((declaration, rest));
        }
        Some("let") => {
            let input = input.take_keyword(KeywordKind::Let, "let")?;
            let (definition, rest) = parse_let_definition(syntax_trees, input, false)?;
            return Ok((ParsedDeclaration::Mathematical(definition), rest));
        }
        Some("boundary") => {
            let input = input.take_contextual("boundary")?;
            return parse_boundary_item(syntax_trees, input);
        }
        Some("data") => {
            let input = input.take_keyword(KeywordKind::Data, "data")?;
            return parse_data_family(syntax_trees, input);
        }
        _ => {}
    }

    let (item, rest) = parse_declared_item(syntax_trees, input)?;
    Ok((ParsedDeclaration::Item(item), rest))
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
            let (mut item, rest) = parse_machine(syntax_trees, input, BodyLanguage::Omega)?;
            item.boundary = true;
            if item.service_reach_is_installation_bound
                && (!item.bodyless || !item.satisfies.is_empty())
            {
                return Err(rest.error_here(
                    "`reaches <= Bound` is legal only on a top-level bodyless `boundary machine` requirement, not on a checked body or realization",
                ));
            }
            Ok((ParsedDeclaration::Item(Item::Machine(item)), rest))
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
    match input.current_word_spelling() {
        Some("package") => {
            let input = input.take_contextual("package")?;
            let (item, rest) = parse_package_declaration(syntax_trees, input)?;
            return Ok((Item::Package(item), rest));
        }
        Some("use") => {
            let input = input.take_keyword(KeywordKind::Use, "use")?;
            let (item, rest) = parse_use_item(syntax_trees, input)?;
            return Ok((Item::Use(item), rest));
        }
        Some("domain") => {
            let input = input.take_contextual("domain")?;
            let (item, rest) = parse_domain_definition(syntax_trees, input)?;
            return Ok((Item::Domain(item), rest));
        }
        Some("const") => {
            let input = input.take_contextual("const")?;
            let (item, rest) = parse_const_definition(syntax_trees, input)?;
            return Ok((Item::Const(item.into()), rest));
        }
        Some("proposition") => {
            let input = input.take_contextual("proposition")?;
            let (item, rest) = parse_proposition_definition(syntax_trees, input)?;
            return Ok((Item::Proposition(item), rest));
        }
        Some("abi") => {
            return Err(input.error_here(
                "`abi \"...\"` was removed; declare an exported `boundary machine ...` and let its satisfied requirement select the calling convention",
            ));
        }
        Some("machine") => {
            let input = input.take_keyword(KeywordKind::Machine, "machine")?;
            let (item, rest) = parse_machine(syntax_trees, input, BodyLanguage::Omega)?;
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
            if item.bodyless && !item.satisfies.is_empty() {
                return Err(rest.error_here(
                    "a bodyless machine must be declared `boundary machine ...;` and bound with `Build::bind_native` in `build.omg`",
                ));
            }
            return Ok((Item::Machine(item), rest));
        }
        Some("capability") => {
            let input = input.take_keyword(KeywordKind::Capability, "capability")?;
            let (item, rest) = parse_capability_definition(syntax_trees, input)?;
            return Ok((Item::Capability(item), rest));
        }
        Some("target") => {
            return Err(input.error_here(
                "`target` declarations were removed; pass the target to the compiler invocation instead",
            ));
        }
        Some("invariant") => {
            return Err(input.error_here(
                "`invariant` declarations were removed; put value invariants in a default domain and behavioral facts in contracts",
            ));
        }
        Some("library") => {
            return Err(input.error_here(
                "`library \"...\" { entry ... }` was removed; declare a `boundary trait` and bind it with `Build::bind_native` returning `ForeignBinding::DllImport { ... }`",
            ));
        }
        Some("measure") => {
            let input = input.take_contextual("measure")?;
            let (item, rest) = parse_measure_definition(syntax_trees, input)?;
            return Ok((Item::Measure(item), rest));
        }
        Some("operator") => {
            return Err(input.error_here_with_kind(
                diagnostics::ParseRefusalKind::RetiredSyntax,
                "standalone `operator` declarations are retired; bind fixed operator tokens on a `machine <token> Name(...)` declaration",
            ));
        }
        Some("host") => {
            return Err(input.error_here(
                "`provides` declarations (including `host ... provides`) are removed; use a `satisfies` adapter or `Build::bind_native` in `build.omg`",
            ));
        }
        Some(word) => {
            if input.at_identifier_then_contextual("provides") {
                return Err(input.error_here(
                    "`provides` declarations are removed; use a `satisfies` adapter or `Build::bind_native` in `build.omg`",
                ));
            }
            match word {
                "platform" => {
                    return Err(input.error_here(
                        "`platform` blocks were removed; declare host operations in a `boundary trait` with per-method `reaches` clauses",
                    ));
                }
                "trait" => {
                    let (item, rest) = parse_trait_definition(syntax_trees, input, false)?;
                    return Ok((Item::Trait(item), rest));
                }
                "asm" if input.at_identifier_then_contextual("machine") => {
                    let input = input
                        .take_contextual("asm")?
                        .take_keyword(KeywordKind::Machine, "machine")?;
                    let (machine, rest) =
                        parse_machine(syntax_trees, input, BodyLanguage::Assembly)?;
                    return Ok((Item::Machine(machine), rest));
                }
                _ => {}
            }
        }
        None => {}
    }

    if input.at_identifier() {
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
        "`abi`",
        "`machine`",
        "`capability`",
        "`let`",
        "`library`",
        "`measure`",
        "`host`",
        "`package`",
        "`platform`",
        "`public`",
        "`trait`",
        "`boundary let`",
        "`boundary requirement`",
        "`boundary data`",
        "`boundary trait`",
    ]))
}
