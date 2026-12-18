// We format and recover canonical source-closure text records using one
// purpose-tagged, fixed-order LF-terminated format. A record starts with
// `omega-source-closure <ver>`, then `target`, `root` (role, request, and
// selected source), `packages N` (each source, navigation, `authored N`
// product requests, and `authored-build M` build requests), `edges N`
// (requester key, purpose, ordinal, request, resolved alias, selected source),
// `catalog-dependencies N`, and `end`. Provider graphs contain no nested
// catalog rows; their observations are flattened at the outer level so
// recovery recursion stays bounded to two levels.
//
// String fields use quoted byte strings (`\"`, `\\`, and lowercase `\xhh` for
// non-printable bytes) so raw caller path spelling survives without assuming
// UTF-8, while semantic string fields still require valid UTF-8. Recovery
// accepts only byte-for-byte canonical input by re-emitting through
// `Writer::verifying`, and both the text and reconstructed binary obey the
// same `maximum_record_bytes` ceiling under a shared `Budget`.

// Scope boundary: this module owns the text wire format and bounded recovery;
// structural graph validation lives in `subject::validation` and binary
// fingerprinting lives in `subject::encoding`.

mod framing;
mod record;
mod requests;

mod source;
mod values;

use super::{
    CanonicalSourceClosureSubjectError as Error, CanonicalSourceClosureSubjectLimits as Limits,
};
