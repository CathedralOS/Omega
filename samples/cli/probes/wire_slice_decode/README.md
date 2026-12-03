# wire_slice_decode

A borrowed byte slice round-trips through the core compact-binary library:
`|compact_binary|::write_blob` writes a length varint then the bytes, and
`read_blob` returns a view of the decode buffer in place (zero-copy, no
allocator). Re-encoding the view reproduces the same three-byte frame.

Codecs are ordinary library machines
([codecs](../../../../wiki/spec/layouts/codecs.md)); a data declaration owns
no compiler-synthesized `decode`.

Compile-checked only: no `Main::exit`, so run a check target, not native.
