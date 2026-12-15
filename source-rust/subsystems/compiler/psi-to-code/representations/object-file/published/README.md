# Published object representation

Stage 14 (`14_placed-functions-to-objects`) publishes each body's linkable
sections, symbols, relocations, entry/bridge objects, and optional retained
replay container through this representation. Stage 15 (`04_bound-framed-machine-to-image`)
consumes these records without linking stage 14.

Only stage 14 links [`issuer/`](issuer/) (`published-object-issuer`), so
downstream consumers cannot forge a `PublishedFunctionObject`,
`ObjectPublication`, `StagedOptimizedRelocationFreeObjectContainer`, or issued
entry/bridge object.
