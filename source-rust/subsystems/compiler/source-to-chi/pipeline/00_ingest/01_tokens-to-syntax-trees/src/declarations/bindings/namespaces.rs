// Parses `package` path declarations (accepting `.` or `::` separators) and
// provides the shared optional-semicolon helper.

use crate::errors::parse_error::ParseError;
use crate::token_input::cursor::{Input, ParseResult};
use syntax_trees::SyntaxTrees;
use syntax_trees::item::PackageDeclaration;
use tokens::PunctuationKind;

pub(crate) fn parse_package_declaration<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, PackageDeclaration> {
    let mut rest = input;
    let path = syntax_trees
        .items
        .try_insert_identifier_path_members(|members| {
            loop {
                let (member, next) = rest.take_identifier()?;
                members.insert(member);
                match next.first_punctuation() {
                    Some(PunctuationKind::Dot) => {
                        rest = next.take_punctuation(PunctuationKind::Dot, ".")?
                    }
                    Some(PunctuationKind::ColonColon) => rest = next.take_path_separator()?,
                    _ => {
                        rest = take_optional_semicolon(next)?;
                        return Ok::<_, ParseError>(());
                    }
                }
            }
        })?;
    Ok((PackageDeclaration { path }, rest))
}

pub(crate) fn take_optional_semicolon<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> Result<Input<'tokens, 'source>, ParseError> {
    if input.at_punctuation(PunctuationKind::Semicolon) {
        input.take_punctuation(PunctuationKind::Semicolon, ";")
    } else {
        Ok(input)
    }
}
