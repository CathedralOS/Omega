// Keyword vocabulary generating `KeywordKind`, `from_lexeme`, and diagnostic spellings
// from one table so Rust's string match dispatches by length before comparing bytes.

// Declaration order is the compact code order shared with keywords.omg.
macro_rules! define_keywords {
    ($($spelling:literal => $kind:ident),* $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        #[repr(u8)]
        pub enum KeywordKind {
            $($kind,)*
        }
        impl KeywordKind {
            pub(super) const IN_CODE_ORDER: &[Self] = &[$(Self::$kind,)*];

            pub fn from_lexeme(lexeme: &str) -> Option<Self> {
                match lexeme {
                    $($spelling => Some(Self::$kind),)*
                    _ => None,
                }
            }
            pub fn lexeme(self) -> &'static str {
                match self {
                    $(Self::$kind => $spelling,)*
                }
            }
        }
    };
}

define_keywords! {
    "as" => As,
    "calling_convention" => CallingConvention,
    "capability" => Capability,
    "contains" => Contains,
    "data" => Data,
    "else" => Else,
    "false" => False,
    "foreign" => Foreign,
    "host" => Host,
    "if" => If,
    "let" => Let,
    "library" => Library,
    "loop" => Loop,
    "machine" => Machine,
    "match" => Match,
    "owns" => Owns,
    "platform" => Platform,
    "public" => Public,
    "return" => Return,
    "self" => SelfValue,
    "state" => State,
    "struct" => Struct,
    "target" => Target,
    "transition" => Transition,
    "true" => True,
    "use" => Use,
    "when" => When,
    "while" => While,
}

#[cfg(test)]
mod tests {
    use super::KeywordKind;

    #[test]
    fn keyword_candidates_require_exact_spelling() {
        for &keyword in KeywordKind::IN_CODE_ORDER {
            assert_eq!(KeywordKind::from_lexeme(keyword.lexeme()), Some(keyword));
        }
        for identifier in ["march", "wheel", "calling_conventioN"] {
            assert_eq!(KeywordKind::from_lexeme(identifier), None);
        }
    }
}
