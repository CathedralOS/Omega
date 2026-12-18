// We group the interpreter host's I/O and descriptor-adjacent import adapters:
// - `buffered_output`: invocation-owned stdout/stderr capture and optional
//   host-stdio streaming shared across root and child components.
// - `descriptor_io`: POSIX and Windows CRT `read`/`write` over finite replay
//   stdin, private output buffers, and optional delegated filesystem descriptors.
// - `descriptor_mode`: MSVCRT `_setmode` translation-mode table for fds 0..=2.
// - `network_address`: typed `inet_makeaddr` / `inet_lnaof` over an
//   invocation-scoped opaque occurrence store.
// - `windows_stdio`: Windows standard-handle and console I/O adapters.

pub(super) mod buffered_output;
pub(super) mod descriptor_io;
pub(super) mod descriptor_mode;
pub(super) mod network_address;
pub(super) mod windows_stdio;
