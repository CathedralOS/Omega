//! Stage 07 issues the call and executable it authenticated together.
#![forbid(unsafe_code)]

// Private-field capability token preventing crates outside the publication
// stage from forging a `PublishedInvocationProgram` or `PublishedSourceFreeInvocation`.

pub struct PublicationIssuer(());
pub const PUBLICATION: PublicationIssuer = PublicationIssuer(());
