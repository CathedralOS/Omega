// Lexical token vocabulary and compact encoding for `tokens`: we separate the decoded
// `TokenKind` and `Token` value views (`kinds.rs`, `token.rs`), the macro-generated
// keyword and punctuation tables (`keywords.rs`, `punctuation.rs`), and the lossless
// 1-byte `CompactTokenKind` codec (`compact.rs`) shared by the lexer and parser.

pub mod compact;
mod keywords;
pub mod kinds;
mod punctuation;
pub mod token;
