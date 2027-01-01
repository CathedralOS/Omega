// Parses `[copy]` and `[linear]` data-property brackets and emits targeted refusals for retired or derived properties.

use crate::token_input::cursor::{Input, ParseResult};
use language_core::Multiplicity;
use syntax_trees::item::DataProperties;
use tokens::PunctuationKind;

pub(crate) fn parse_property_brackets<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, DataProperties> {
    if !input.at_punctuation(PunctuationKind::LeftBracket) {
        return Ok((DataProperties::default(), input));
    }

    let mut properties = DataProperties::default();
    let mut input = input.take_punctuation(PunctuationKind::LeftBracket, "[")?;
    while !input.at_punctuation(PunctuationKind::RightBracket) {
        let (name, next) = input.take_identifier()?;
        let spelling = name.as_str(&input);
        match spelling {
            "copy" | "linear" => {
                let requested = if spelling == "copy" {
                    Multiplicity::Unrestricted
                } else {
                    Multiplicity::Linear
                };
                // Neither property spells the default, so the multiplicity itself
                // records whether the list already contained a declaration.
                if properties.multiplicity == requested {
                    return Err(next.error_here(format!("duplicate type property `{spelling}`")));
                }
                if properties.multiplicity != Multiplicity::Affine {
                    let previous = if properties.multiplicity == Multiplicity::Linear {
                        "linear"
                    } else {
                        "copy"
                    };
                    return Err(next.error_here(format!(
                        "type properties `[copy]` and `[linear]` are mutually exclusive; \
                         `{previous}` was already declared"
                    )));
                }
                properties.multiplicity = requested;
            }
            "erased" => {
                if properties.erased {
                    return Err(next.error_here("duplicate type property `erased`"));
                }
                properties.erased = true;
            }
            "zero_init" => {
                return Err(next.error_here(
                    "`[zero_init]` was removed; zero-initialization validity is derived automatically from the type's default domain and zero case",
                ));
            }
            // `wiki/spec/resources/suspension.md`: "Omega has no data property
            // or generic bound for suspension, CPU affinity, host-thread
            // affinity or address stability. `carry(...)` is invalid on
            // nominal data, transparent aliases and binders".
            "carry" => {
                return Err(input.error_here(
                    "`carry(...)` is not a valid type property; Omega has no type property for suspension, thread affinity, or address stability",
                ));
            }
            "send" => {
                return Err(next.error_here(
                    "type property `[send]` is retired: Omega has no data property or generic bound for suspension or thread affinity",
                ));
            }
            "sized" => {
                return Err(next.error_here(
                    "type property `sized` is computed from the data shape and cannot be declared",
                ));
            }
            other => {
                return Err(next.error_here(format!(
                    "unknown type property `{other}`; declared properties are `copy`, `linear`, and `erased`"
                )));
            }
        }
        input = next;
        let Some(after_comma) = input.take_comma()? else {
            break;
        };
        input = after_comma;
    }

    let input = input.take_punctuation(PunctuationKind::RightBracket, "]")?;
    Ok((properties, input))
}
