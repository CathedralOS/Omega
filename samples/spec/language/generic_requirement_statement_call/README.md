# Generic requirement statement call

The [valid program](local/main.omg) calls the boundary requirement
`Mark::record::<T>(held, label, hits)` from `notify<T>`. The requirement
and the caller each declare a type parameter. Passing the caller’s `T`
selects the requirement’s formal `@T`, which accepts the shared reference
`held`. The selected provider writes `label` through `hits`. Calling
`notify` with `i32` and `u8` must leave the two counters at 9 and 5.

The [invalid program](invalid_local/main.omg) passes `@label` in place
of `held`. Both calls from `main` choose `T == u64`, so the argument fits
both concrete calls. Checking the generic declaration must reject
`@label` at the boundary call because another caller could choose `i32`.
Replacing `@label` with `held` makes the program valid.
