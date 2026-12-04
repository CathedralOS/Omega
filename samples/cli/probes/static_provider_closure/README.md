# Static provider closure

Run `omega run samples/cli/systems/static_provider_closure/main.omg`.
Expected exit: 0. The portable service calls a specifically selected raw map,
through explicit requirement selection, implementation qualification, a Unit
statement and a generic helper. Every result must come from that map even
though Build selects a different raw provider for runtime raw bindings.

The raw map's members call the plain machines `raw_provider_read` and
`raw_provider_fill`, and `OtherRawProvider` is a second named
implementation of `RawSource`. Build's selection of `OtherRawProvider` does
not retarget that map. The caller has only the portable binding; it neither manufactures a
raw binding nor searches for an implementation. The ../invalid_static_provider_closure twin calls
`RawProvider::missing` and rejects. The compiler retains the exact requirement,
selected map and realization beneath the portable provider, independently of
Build's runtime raw-provider selection.
