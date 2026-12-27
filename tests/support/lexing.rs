//! Construct retained tokens through the lexer's public entry point.
use super::lexing;

pub struct Lexer<'text>(&'text str);
impl<'text> Lexer<'text> {
    pub fn new(text: &'text str) -> Self {
        Self(text)
    }
    pub fn tokenize(self) -> Result<tokens::TokenStream<'static>, lexing::LexError> {
        lex_retained(tokens::SlabStr::from(self.0))
    }
}

pub fn lex_retained(
    source: tokens::SlabStr,
) -> Result<tokens::TokenStream<'static>, lexing::LexError> {
    let tokens = lexing::lex_unit_reusing(&source, &mut tokens::TokenScratch::default())?;
    Ok(tokens.retain_source(source.clone()))
}
