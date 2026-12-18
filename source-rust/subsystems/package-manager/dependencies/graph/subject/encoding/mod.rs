// We encode a validated `CanonicalSourceClosureSubject` into a deterministic
// binary byte stream and derive its domain-separated fingerprint. `selection`
// frames the target profile, root/dependency selections, projections, and
// catalog dependencies; `source` frames package keys, lineages, and immutable
// resolutions; and `framing` owns the bounded little-endian `Encoder` and
// digest helper. Both materializing (`encode_subject`) and dry-run counting
// (`validate_subject_encoding`) share the same `encode_subject_to` writer so
// length-ceiling checks never drift from the real wire layout.

// Scope boundary: this module only enforces canonical framing and byte/count
// ceilings. It assumes structural graph invariants (ordering, reachability,
// acyclicity, and alias uniqueness) were already checked by `subject::validation`.

pub(crate) mod framing;
mod selection;
mod source;

pub(super) use framing::fingerprint;
pub(super) use selection::{encode_subject, validate_subject_encoding};
