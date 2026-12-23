// Parses `use` file imports, checks alias uniqueness, manages core packed-integer
// `asm` contract imports, and attaches product-operand qualifier spans.

use crate::errors::parse_error::ParseError;
use crate::token_input::cursor::{Input, ParseResult};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::UseItem;
use tokens::PunctuationKind;

pub(crate) fn parse_use_item<'tokens, 'source>(
    trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, UseItem> {
    let (root, mut rest) = if input.at_punctuation(PunctuationKind::LeftBrace) {
        let (root, rest) = input
            .take_punctuation(PunctuationKind::LeftBrace, "{")?
            .take_identifier()?;
        let rest = rest
            .take_punctuation(PunctuationKind::RightBrace, "}")?
            .take_punctuation(PunctuationKind::Slash, "/")?;
        (Some(root), rest)
    } else {
        (None, input)
    };
    let mut item = UseItem {
        root,
        ..UseItem::default()
    };
    item.components = trees.items.try_insert_identifier_path_members(|members| {
        loop {
            let (component, next) = file_component(rest)?;
            if next.at_punctuation(PunctuationKind::Dot) {
                let extension = next.take_punctuation(PunctuationKind::Dot, ".")?;
                (item.alias, rest) = parse_extension(extension, rest, &component)?;
                item.span = input.source_span_until(rest);
                rest = rest.take_punctuation(PunctuationKind::Semicolon, ";")?;
                members.insert(component);
                return Ok::<_, ParseError>(());
            }
            rest =
                next.take_punctuation(PunctuationKind::Slash, "/ or the .omg filename extension")?;
            members.insert(component);
        }
    })?;
    Ok((item, rest))
}

fn parse_extension<'tokens, 'source>(
    extension: Input<'tokens, 'source>,
    stem_start: Input<'tokens, 'source>,
    stem: &Identifier,
) -> ParseResult<'tokens, 'source, Identifier> {
    let rest = extension.take_contextual("omg")?;
    if rest.at_contextual("as") {
        let at_alias = rest.take_contextual("as")?;
        if !at_alias.at_identifier() {
            return Err(at_alias.error_here_with_kind(
                diagnostics::ParseRefusalKind::InvalidImport,
                "expected a file import alias",
            ));
        }
        return at_alias.take_identifier();
    }
    if stem_start.at_identifier() && stem_start.first_source_span() == Some(stem.source_span()) {
        return Ok((stem.clone(), rest));
    }
    Err(rest.error_here_with_kind(
        diagnostics::ParseRefusalKind::InvalidImport,
        "this filename needs an explicit file alias (as name)",
    ))
}

// Merges contiguous tokens with no intervening whitespace into one logical
// filename segment (so hyphenated or multi-token stems stay intact).
fn file_component<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Identifier> {
    let mut rest = input;
    let mut end = None;
    while let Some(token) = rest.first_token() {
        if end.is_some_and(|end| end != token.span.start)
            || !language_core::logical_filename::is_component(rest.spelling(token))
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

fn is_packed_contract_import_path(trees: &SyntaxTrees, import: &UseItem) -> bool {
    use language_core::inline_assembly::{
        PACKED_INTEGER_CONTRACTS_COMPONENTS, PACKED_INTEGER_CONTRACTS_ROOT,
    };

    let components = trees.items.identifier_path_members(import.components);
    let (root, components) = match (&import.root, components) {
        (Some(root), path) | (None, [root, path @ ..]) => (root, path),
        (None, []) => return false,
    };
    components.len() == PACKED_INTEGER_CONTRACTS_COMPONENTS.len()
        && root.as_str(trees) == PACKED_INTEGER_CONTRACTS_ROOT
        && components
            .iter()
            .map(|component| component.as_str(trees))
            .eq(PACKED_INTEGER_CONTRACTS_COMPONENTS)
}

/// Core's packed-integer instruction contracts are reached only through `asm`.
/// A written import of that file would turn the instructions back into
/// ordinary callable core API.
pub(crate) fn reject_packed_contract_imports(
    trees: &SyntaxTrees,
    roots: &syntax_trees::ParsedRootItems,
) -> Result<(), ParseError> {
    for handle in &roots.items[roots.import_range.clone()] {
        let syntax_trees::item::Item::Use(import) = trees.root_item(*handle) else {
            continue;
        };
        if is_packed_contract_import_path(trees, import) {
            return Err(ParseError::with_kind(
                diagnostics::ParseRefusalKind::InvalidImport,
                "cannot import `assembly_packed_integer.omg`; write checked assembly instructions in an `asm machine` instead",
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
        qualifiers: HandleSpan::empty(),
        span: site,
    });
    let handle = trees.push_root_item(item);
    let position = if roots.import_range.is_empty() {
        0
    } else {
        roots.import_range.end
    };
    roots.items.push(handle);
    roots.items[position..].rotate_right(1);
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
    // The import range can include unrelated declarations. Count only aliases
    // and keep the single-pass path for files in strict spelling order.
    let mut previous = "";
    let mut increasing = true;
    let mut alias_count = 0;
    for (name, _) in aliases.clone() {
        increasing &= previous < name;
        previous = name;
        alias_count += 1;
    }
    if increasing {
        return Ok(());
    }

    // Sixteen entries cover nine in ten unordered files in the compiler
    // and library sample. Only larger sets need a separate allocation.
    let missing = Identifier::default();
    let mut inline = [("", &missing); 16];
    let mut overflow;
    let ordered = if alias_count <= inline.len() {
        for (slot, alias) in inline.iter_mut().zip(aliases) {
            *slot = alias;
        }
        &mut inline[..alias_count]
    } else {
        overflow = Vec::with_capacity(alias_count);
        overflow.extend(aliases);
        overflow.as_mut_slice()
    };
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

    if roots.import_range.is_empty() || !qualifiers.has_uses() {
        return;
    }
    let occurrences = qualifiers.take_occurrences(trees, roots);
    if occurrences.is_empty() {
        return;
    }
    for handle in &roots.items[roots.import_range.clone()] {
        let Item::Use(UseItem { alias, .. }) = trees.root_item(*handle) else {
            continue;
        };
        let name = alias.as_str(trees);
        let first = occurrences.partition_point(|(alias, _)| *alias < name);
        let rest = &occurrences[first..];
        let count = rest.partition_point(|(alias, _)| *alias == name);
        if count != 0 {
            let span = trees
                .items
                .insert_file_qualifiers(rest[..count].iter().map(|&(_, usage)| usage));
            trees.items.set_import_qualifiers(*handle, span);
        }
    }
}
