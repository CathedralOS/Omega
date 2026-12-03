# Wire Domain Member

Compile-scope probe: wire `#N` tags combined with a domain-qualified
borrowed-slice member, encoded by the core compact-binary library.

- `domain [u8]::Utf8 requires valid_utf8` — slice-carrier domain.
- `LabelMessage { #0 count: u32; #1 label: @[u8] in Utf8 }` — the owner's
  member adapter names the removed domain in a cast and hands the bytes to
  `|compact_binary|::blob_field`, so the frame is the same length varint and
  raw bytes a plain `@[u8]` uses.
- Frame for `{ count: 7, label: "hi" }`: era 0x00, tag0 0x00, 0x07,
  tag1 0x01, len 0x02, 'h' 'i' — 7 bytes.

Codecs are ordinary library machines
([codecs](../../../../wiki/spec/layouts/codecs.md)); a data declaration owns
no compiler-synthesized `encode`.

Compile-checked only (no ProcessExit provider). The checker does not yet read
a domain-qualified slice type as a static type-equality operand, which the
member adapter's `Kind == @[u8] in Utf8` needs.
