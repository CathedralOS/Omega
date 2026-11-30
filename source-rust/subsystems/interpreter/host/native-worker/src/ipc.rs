//! Private worker process transport, authenticated IPC channel, wire codec,
//! shared file-backed memory mappings, and worker entrypoint.

pub(crate) mod channel;
pub(crate) mod shared_backing;
pub(crate) mod wire;
pub(crate) mod worker;
