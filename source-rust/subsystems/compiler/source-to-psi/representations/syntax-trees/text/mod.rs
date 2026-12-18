//! Retained source text pages and identifier/path syntax nodes.

// Raw source files are retained once per file as `Arc<str>` buffers inside
// `SyntaxTextOwner`, keyed by process-wide monotonic generation IDs. Each
// `Identifier` either borrows a byte slice from one of those retained buffers
// via `(Handle<RetainedSource>, SourceSpan)` or owns a synthesized `Box<str>`,
// so cloning or copying syntax trees does not duplicate authored identifier
// strings.

pub mod identifiers;
pub mod owner;
