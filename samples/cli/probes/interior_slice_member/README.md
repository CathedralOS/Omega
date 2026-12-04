# interior_slice_member

A borrowed scalar slice member carries its runtime element count through
wire encode: `Telemetry { readings: main.source[1..4] }` takes the interior
subslice at the member value without an `@`, then the core compact-binary
library's `encode` frames it length-delimited through the owner's
`packed_slice_field` adapter: 8 bytes.

Codecs are ordinary library machines
([codecs](../../../../wiki/spec/layouts/codecs.md)); a data declaration owns
no compiler-synthesized `encode`.

Compile-checked only: no `Main::exit`, so run a check target, not native.
The checker does not yet specialize field reflection over a record with a
lifetime parameter.
