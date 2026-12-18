// Source-issued custody metadata that travels alongside published Terminal Psi.
//
// - `selections`: owns `TerminalSourceSelections`, binding authenticated
//   `SelectionQuestions` and sorted invocation consent IDs to a program's exact
//   custody identity so captured Build executions cannot exceed source consent.
// - `entry`: produces `PublishedEntryMetadata` from a portable artifact and its
//   authenticated `ProductSchemaCustody`, recording per-declaration entry and
//   calling-policy custody outcomes.

// Scope boundary: decoding a saved `.psi` artifact never reconstructs
// `TerminalSourceSelections`; only Stage 07 publication attaches it.

pub(crate) mod entry;
pub(crate) mod selections;
