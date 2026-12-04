# plural_named_witnesses

Plural witnesses: three readiness records whose data `requires` states each fact, passed through `invoke::<Token, TokenProducer>` and its `Order::produce` requirement; the caller keeps the first and third the producer returns.

Compile-checked only: no standard-library dependency and
no `Main::exit` — run a check target, not native.

The probe used `proposition ... evidence Evidence` premises with named output
lanes. The owner retired those forms
([mathematical bindings](../../../../wiki/spec/proofs/mathematical_bindings.md#scope)),
so each witness is now an ordinary record whose data `requires` states its fact,
passed through a generic conformance like any value.
