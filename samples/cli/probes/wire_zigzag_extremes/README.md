# wire_zigzag_extremes

Signed extremes round-trip through the core compact-binary library:
`i64::MIN`, `i64::MAX` and the i32 extremes pass bit-exact through
`|compact_binary|::write_signed` and `read_signed`, ten and five bytes each.
Zigzag is a bit operation, not a range case.

Codecs are ordinary library machines
([codecs](../../../../wiki/spec/layouts/codecs.md)); a data declaration owns
no compiler-synthesized `encode`.

Compile-checked only: no `Main::exit`, so run a check target, not native.
