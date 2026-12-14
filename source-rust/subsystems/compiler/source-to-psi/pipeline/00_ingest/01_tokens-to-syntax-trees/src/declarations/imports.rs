use crate::errors::parse_error::ParseError;
use crate::token_input::cursor::{Input, ParseResult};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::UseItem;
use tokens::{PunctuationKind as P, TokenKind};

pub(crate) fn parse_use_item<'tokens, 'source>(
    trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, UseItem> {
    let (root, mut rest) = if input.at_punctuation(P::LeftBrace) {
        let (root, rest) = input
            .take_punctuation(P::LeftBrace, "{")?
            .take_identifier()?;
        let rest = rest
            .take_punctuation(P::RightBrace, "}")?
            .take_punctuation(P::Slash, "/")?;
        (Some(root), rest)
    } else {
        (None, input)
    };
    let mut components = HandleSpan::empty();
    let stem = loop {
        let beginning = rest;
        let (component, next) = file_component(rest)?;
        let implicit_alias = beginning.first_token().is_some_and(|token| {
            token.kind == TokenKind::Identifier && token.span == component.source_span().span
        });
        let is_last = next.at_punctuation(P::Dot);
        let stem = (is_last && implicit_alias).then(|| component.clone());
        components.push_contiguous(trees.items.append_identifier_path_member(component));
        if is_last {
            rest = next.take_punctuation(P::Dot, ".")?.take_contextual("omg")?;
            break stem;
        }
        rest = next.take_punctuation(P::Slash, "/ or the .omg filename extension")?;
    };
    let alias = if rest.at_contextual("as") {
        let at_alias = rest.take_contextual("as")?;
        if !at_alias.at_identifier() {
            return Err(at_alias.error_here_with_kind(
                diagnostics::ParseRefusalKind::InvalidImport,
                "expected a file import alias",
            ));
        }
        let (alias, next) = at_alias.take_identifier()?;
        rest = next;
        alias
    } else {
        stem.ok_or_else(|| {
            rest.error_here_with_kind(
                diagnostics::ParseRefusalKind::InvalidImport,
                "this filename needs an explicit file alias (as name)",
            )
        })?
    };
    Ok((
        UseItem {
            qualifiers: Vec::new(),
            root,
            components,
            alias,
            span: input.source_span_until(rest),
        },
        rest.take_punctuation(P::Semicolon, ";")?,
    ))
}

fn file_component<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Identifier> {
    let mut rest = input;
    let mut end = None;
    while let Some(token) = rest.first_token() {
        let spelling = rest.spelling(token);
        if end.is_some_and(|end| end != token.span.start)
            || !language_core::logical_filename::is_component(spelling)
        {
            break;
        }
        end = Some(token.span.end);
        rest = rest.expect_token()?.1;
    }
    if end.is_none() {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::InvalidImport,
            "expected a logical filename component",
        ));
    }
    Ok((input.name_until(rest), rest))
}

/// Core's packed-integer instruction contracts are reached only through `asm`.
/// A written import of that file would turn the instructions back into
/// ordinary callable core API.
pub(crate) fn reject_packed_contract_imports(
    trees: &SyntaxTrees,
    roots: &syntax_trees::ParsedRootItems,
) -> Result<(), ParseError> {
    use language_core::inline_assembly::{
        PACKED_INTEGER_CONTRACTS_COMPONENTS, PACKED_INTEGER_CONTRACTS_ROOT,
    };
    for handle in &roots.items[roots.import_range.clone()] {
        let syntax_trees::item::Item::Use(import) = trees.root_item(*handle) else {
            continue;
        };
        let root = import.root.as_ref().map(|name| name.as_str(trees));
        let components = trees.items.identifier_path_members(import.components);
        let names_contracts = match root {
            Some(root) => {
                root == PACKED_INTEGER_CONTRACTS_ROOT
                    && components.len() == PACKED_INTEGER_CONTRACTS_COMPONENTS.len()
                    && components
                        .iter()
                        .zip(PACKED_INTEGER_CONTRACTS_COMPONENTS)
                        .all(|(component, expected)| component.as_str(trees) == expected)
            }
            None => {
                components.len() == PACKED_INTEGER_CONTRACTS_COMPONENTS.len() + 1
                    && components[0].as_str(trees) == PACKED_INTEGER_CONTRACTS_ROOT
                    && components[1..]
                        .iter()
                        .zip(PACKED_INTEGER_CONTRACTS_COMPONENTS)
                        .all(|(component, expected)| component.as_str(trees) == expected)
            }
        };
        if names_contracts {
            return Err(ParseError::with_kind(
                diagnostics::ParseRefusalKind::InvalidImport,
                "cannot import `assembly_packed_integer.omg`; write checked assembly instructions in an `asm { ... }` block instead",
                import.span,
            ));
        }
    }
    Ok(())
}

/// Import the packed-integer instruction contracts for this file's `asm`
/// regions under the alias the assembly desugar names.
pub(crate) fn import_packed_contracts(
    trees: &mut SyntaxTrees,
    roots: &mut syntax_trees::ParsedRootItems,
    site: source_text::SourceSpan,
) {
    use language_core::inline_assembly::{
        PACKED_INTEGER_CONTRACTS_ALIAS, PACKED_INTEGER_CONTRACTS_COMPONENTS,
        PACKED_INTEGER_CONTRACTS_ROOT,
    };
    let mut components = HandleSpan::empty();
    for component in PACKED_INTEGER_CONTRACTS_COMPONENTS {
        components.push_contiguous(
            trees
                .items
                .append_identifier_path_member(Identifier::new(component, site)),
        );
    }
    let item = syntax_trees::item::Item::Use(UseItem {
        root: Some(Identifier::new(PACKED_INTEGER_CONTRACTS_ROOT, site)),
        components,
        alias: Identifier::new(PACKED_INTEGER_CONTRACTS_ALIAS, site),
        qualifiers: Vec::new(),
        span: site,
    });
    let handle = trees.push_root_item(item);
    let position = if roots.import_range.is_empty() {
        0
    } else {
        roots.import_range.end
    };
    roots.items.insert(position, handle);
    if roots.import_range.is_empty() {
        roots.import_range = position..position + 1;
    } else {
        roots.import_range.end += 1;
    }
}

pub(crate) fn check_file_aliases(
    trees: &SyntaxTrees,
    roots: &syntax_trees::ParsedRootItems,
    source: &str,
) -> Result<(), ParseError> {
    if roots.import_range.len() <= 1 {
        return Ok(());
    }
    let aliases = roots.items[roots.import_range.clone()]
        .iter()
        .filter_map(|root| {
            if let syntax_trees::item::Item::Use(UseItem { alias, .. }) = trees.root_item(*root) {
                Some((alias.as_str(trees), alias))
            } else {
                None
            }
        });
    // Strict order proves uniqueness without allocating a sort buffer.
    if aliases.clone().is_sorted_by(|left, right| left.0 < right.0) {
        return Ok(());
    }
    let mut ordered = Vec::with_capacity(roots.import_range.len());
    ordered.extend(aliases);
    ordered.sort_unstable_by_key(|&(name, alias)| (name, alias.source_span().span.start));
    for pair in ordered.windows(2) {
        let (first_name, first_alias) = pair[0];
        let (second_name, second_alias) = pair[1];
        if first_name == second_name {
            let original_import_position =
                source_text::SourcePosition::of(source, first_alias.source_span().span.start);
            return Err(ParseError::with_kind(
                diagnostics::ParseRefusalKind::InvalidImport,
                format!(
                    "duplicate file import alias `{first_name}`, first imported at line {}, column {}",
                    original_import_position.line, original_import_position.column
                ),
                second_alias.source_span(),
            ));
        }
    }
    Ok(())
}

/// A root binding names a Product declaration without asking Build to check that
/// file as host code. Keep the ordinary import if the alias also appears in a
/// type, call, contract or any other use outside those operands.
pub(crate) fn mark_product_operand_imports(
    trees: &mut SyntaxTrees,
    roots: &syntax_trees::ParsedRootItems,
    qualifiers: &crate::token_input::file_qualifiers::FileQualifiers<'_>,
) {
    use syntax_trees::item::Item;

    if roots.import_range.is_empty() {
        return;
    }
    let mut occurrences = qualifiers.occurrences(trees, roots);
    if occurrences.is_empty() {
        return;
    }
    for handle in &roots.items[roots.import_range.clone()] {
        if occurrences.is_empty() {
            break;
        }
        let Item::Use(UseItem { alias, .. }) = trees.root_item(*handle) else {
            continue;
        };
        let Ok(alias_index) =
            occurrences.binary_search_by_key(&alias.as_str(trees), |&(name, _)| name)
        else {
            continue;
        };
        let uses = occurrences.remove(alias_index).1;
        let mut item = trees.root_item(*handle).clone();
        if let Item::Use(UseItem { qualifiers, .. }) = &mut item {
            *qualifiers = uses;
        }
        trees.items.replace_item(*handle, item);
    }
}
