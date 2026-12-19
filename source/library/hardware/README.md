# Hardware

The bundled `hardware` package works without `system` or a hosted runtime.
Import `{omega}/build/dependency.omg` in `build.omg` and add the dependency
inside `build`:

```omega
_ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
```

Use [portable lanes](simd/README.md) when the operation matters more than the
instruction. For example, add sixteen byte pairs with independent wrapping:

```omega
use {hardware}/simd/simd.omg;
use {hardware}/simd/u8x16.omg;

machine add_bytes(left: @|simd|::Lanes<u8, 16>, right: @|simd|::Lanes<u8, 16>) -> |simd|::Lanes<u8, 16> {
    |u8x16|::wrapping_add(left, right)
}
```

For a specific instruction, select the [x86-64](x86_64/README.md) or
[AArch64](aarch64/README.md) module and prove any required CPU features
before calling it. [Cache hints](cache_memory.omg) take ordinary borrows.
Compiler primitives live separately in [core](../core/hardware/).
