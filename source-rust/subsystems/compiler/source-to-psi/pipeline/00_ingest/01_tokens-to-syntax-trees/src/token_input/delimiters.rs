use crate::token_input::cursor::Input;
use tokens::PunctuationKind;

pub(crate) fn find_top_level_punctuation(
    input: Input<'_, '_>,
    delimiter: PunctuationKind,
) -> Option<usize> {
    input.find_top_level_punctuation_raw(delimiter)
}
