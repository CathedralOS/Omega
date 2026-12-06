# Conversions that use a caller's buffer

The [local program](local/main.omg) encodes a pair of bytes into two formats
with different tags and field orders. Each conversion receives exclusive access
to caller-supplied storage. An error returns that storage to the caller. A
successful conversion returns a frame over the same storage. See the
[conversion contract](../../../../wiki/spec/layouts/codecs.md).

Both encoders guard a call to their nested `emit` machine. The caller proves
the buffer has at least three bytes. In return, `emit` promises an `Ok`
result. This is the fact that lets the enclosing `try_from` prove its
sufficient-capacity guarantee under the [explicit call contract
rule](../../../../wiki/spec/language/state_contracts.md#explicit-call-contracts).

The program checks ordinary and endpoint byte values, a two-byte buffer and a
malformed tag. It inspects the returned storage and its neighbors to catch
unexpected writes. The [invalid twin](invalid_local/main.omg) lowers only the
first encoder's guard to two bytes. At length two the unchanged three-byte
precondition fails at the call to `emit`.
