# wire_canonical_varint

Canonical-LEB128 enforcement through the core compact-binary library:
`|compact_binary|::read_unsigned` rejects an overlong zero group and payload
bits beyond u64 (both return `UnsignedRead::Invalid`), while the canonical
ten-group `u64::MAX` word reads back with its cursor at 10.

Codecs are ordinary library machines
([codecs](../../../../wiki/spec/layouts/codecs.md)); a data declaration owns
no compiler-synthesized `decode`.

Compile-checked only: no `Main::exit`, so run a check target, not native.
