// Groups the wire codecs for structural access metadata: access modes (`mode`),
// machine view inputs (`inputs`), validated field-placement views (`views`),
// and storage lifecycle plans (`lifecycles`). Both `views` and `lifecycles`
// share `views::encode_placement` / `views::decode_placement` so every decoded
// `ValidatedPlacement` is re-validated through `PlacementSnapshot::validate`.

pub mod inputs;
pub mod lifecycles;
pub mod mode;
pub mod views;
