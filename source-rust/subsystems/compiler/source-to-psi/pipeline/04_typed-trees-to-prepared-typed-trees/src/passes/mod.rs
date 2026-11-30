//! The passes of typed preparation, one module each. Their order is the list
//! in `src/lib.rs`.

pub(super) mod conformance_headers;
pub(super) mod default_arguments;
pub(crate) mod domain_applications;
pub(super) mod integer_families;
pub(crate) mod specialization;
