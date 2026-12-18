// We own the private transport layer between the host interpreter and its
// isolated native provider worker: authenticated duplex channels (`channel`),
// bounded length-prefixed framing (`wire`), and file-backed shared memory
// mappings (`shared_backing`).
//
// Transport framing and shared pages carry only physical bytes and structural
// bounds; semantic admission, ownership, and loan lifetimes stay above this
// module.

pub(crate) mod channel;
pub(crate) mod shared_backing;
pub(crate) mod wire;
