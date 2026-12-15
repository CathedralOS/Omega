# Encoded machine bodies and entries ready for layout

`EncodedFunctionBody` and the entry wrappers in `entries` are the issued
stage 11-to-12 handoff. Only selected-form encoding (stage 11) holds the
capability in [`issuer/`](issuer/src/lib.rs) needed to construct them. Layout
resolution (stage 12) consumes these records without linking stage 11.

Start at [`src/lib.rs`](src/lib.rs) for function bodies and
[`src/entries.rs`](src/entries.rs) for callable, private, foreign-adapter,
hosted, physical and fixed-activation entry encodings.
