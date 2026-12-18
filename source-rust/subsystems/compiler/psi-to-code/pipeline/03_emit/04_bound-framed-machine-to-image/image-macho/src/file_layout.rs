// We compute the byte and virtual-address layout (`MachOImagePlan`) for Mach-O
// `MH_EXECUTE` and `MH_DYLIB` containers across `__PAGEZERO`, `__TEXT`,
// optional `__DATA`, and `__LINKEDIT` (rebase, bind, export trie, symbol
// table, string table, and code-signature payloads).
//
// `constants` holds Apple `<mach-o/loader.h>` record sizes and header flags,
// `layout` provides alignment helpers, `bytes` wraps little-endian
// `OutputBuffer` writes, and `plan` computes the container offsets.

pub(crate) mod bytes;

pub(crate) mod constants;

pub(crate) mod layout;

pub(crate) mod plan;
