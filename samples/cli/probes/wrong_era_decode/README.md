# wrong_era_decode

Decode accepts only the schema's CURRENT era: the core compact-binary
library's `decode_record` reads an era word before any field, so a hand-built
buffer whose era byte is 5 against era zero yields `DecodeResult::Invalid`
before construction.

Codecs are ordinary library machines
([codecs](../../../../wiki/spec/layouts/codecs.md)); a data declaration owns
no compiler-synthesized `decode`.

Compile-checked only: no `Main::exit`, so run a check target, not native.
