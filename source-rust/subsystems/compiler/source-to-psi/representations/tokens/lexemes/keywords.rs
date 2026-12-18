// Keyword vocabulary generating `KeywordKind`, `from_lexeme`, and diagnostic spellings
// from one table so Rust's string match dispatches by length before comparing bytes.

// @Volatile: keep the variant list in sync with `KEYWORDS`, `encode_keyword_offset`,
// and the `PUNCT_BASE` / `INT_BASE` / `FLOAT_BASE` offsets in `compact.rs`.
macro_rules! define_keywords {
    ($($spelling:literal => $kind:ident),* $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum KeywordKind {
            $($kind,)*
        }
        impl KeywordKind {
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
