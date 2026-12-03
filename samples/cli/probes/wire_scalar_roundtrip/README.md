# Wire Scalar Roundtrip

Compile-scope probe: `#N name: T` wire field tags with the core
compact-binary library's ordinary encode and decode machines.

- `data Frame { #0 code: u32; #1 level: i32; }` — numbered fields are
  the wire order.
- `frame_fields` visits the runtime fields with `|compact_binary|::scalar_field`;
  `frame_plan` plans them with `plan_scalar`, and `frame_construct`
  establishes the Frame from the checked slots.
- `|compact_binary|::encode` then `decode_record` round-trip the value;
  `written`/`read` count codec bytes.

Codecs are ordinary library machines
([codecs](../../../../wiki/spec/layouts/codecs.md)); a data declaration owns
no compiler-synthesized `encode` or `decode`.

Compile-checked only (no ProcessExit provider):

```sh
mbx run -p omega -- --check samples/cli/probes/wire_scalar_roundtrip/main.omg
```
