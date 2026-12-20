# Windows filesystem calls

From the [Windows adapter](../adapter/provider.omg), follow [impl.omg](impl.omg)
to the operation. The `*_native.omg` files declare the corresponding external
calls. [Native declarations](native.omg) and [handle storage](private_handles.omg)
are shared across operations.

| Operation | Start here | Follow |
| --- | --- | --- |
| Resolve a path | [UTF-16 conversion](../../../text/platforms/windows/utf8.omg) and [queries](path_query.omg) | [Path calls](path_query_native.omg) |
| Read a directory | [Enumeration](directory.omg) and [entry decoding](directory_entry.omg) | [Directory calls](directory_native.omg) and [metadata](metadata.omg) |
| Read or write bytes | [Transfer](transfer.omg) | [Position](position.omg), [locks](lock.omg) and [transfer calls](transfer_native.omg) |
| Inspect a reparse point | [Reparse operations](reparse.omg) and [data](reparse_data.omg) | [Reparse calls](reparse_native.omg) |
| Control an open file | [File control](file_control.omg) | [Control calls](file_control_native.omg) |

For a Windows symbolic link, call `WindowsFilesystemHost::symlink(target, link, kind)`
with `SymlinkTarget::File` or `SymlinkTarget::Directory`. The target can be
absent. The portable two-path operation cannot express this distinction.
The native call returns zero or a negated Win32 error, including -1314
when the host denies symbolic link creation.

[Removal](../removal) · [Shared path rules](../../../../filesystem_host.omg) · [System services](../../../../README.md)
