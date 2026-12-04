//! Private worker process transport, authenticated IPC channel, wire codec,
//! and shared file-backed memory mappings.

pub(crate) mod channel;
pub(crate) mod shared_backing;
pub(crate) mod wire;
