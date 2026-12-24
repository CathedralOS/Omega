# May-write codec argument

The local program passes a reference returned by `choose` to the encoder as
its output cursor. When `choose` returns `@mutable chosen`, the encoder can
change `chosen` while `other` keeps its initial value of 1. The next statement
can safely read `items[other]` from the four-element array.
[Qualified program](local/main.omg) · [Invocation contracts](../../../../wiki/spec/language/state_contracts.md)

The encoder writes the compact-binary discriminator and field number, then
calls the bundled `write_blob` to write the length and payload. The program
checks the five frame bytes `00 00 02 48 69`, the cursor value 5, and the
array element 7. [Compact binary policy](../../../../wiki/spec/layouts/codecs.md#compact-binary-policy)

The negative program changes the selector to `false`. The encoder now writes
its cursor through `@mutable other`, so the previous index bound no longer
holds. The compiler must reject the read of `items[other]`.
[Negative program](invalid_local/main.omg)

Run the maintained pair from the repository root.

```sh
./target/release/xtask sample-gate --target linux_x86_64 --filter samples/spec/layouts/may_write_codec_argument
```
