# Shared byte-view rebinding

A writable local can hold views from two independent input lifetimes. In `local`, `cursor` starts on the first byte array, then points at the second. The helper reads 5 and 29 through the same local, and the caller checks both backing arrays afterward. [Carried-loan transport](../../../../wiki/spec/language/lifetimes.md#carried-loan-transport)

The `invalid_local` twin adds a write through the rebound view. Declaring `cursor` with `mutable` allows replacing its view. Writing the bytes requires a view with mutable access. [Owned local mutability](../../../../wiki/spec/language/ownership.md#owned-local-mutability)
