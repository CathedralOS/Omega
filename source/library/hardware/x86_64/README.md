# `omega::hardware::x86_64` — Layer 1 x86-64 SIMD library

Safe, 1-to-1 per-architecture SIMD wrappers over Omega's checked Layer 0 x86-64 `asm` instruction catalog, organized by ISA extension with zero `Unsafe`.

Select the bundled `hardware` package in `build.omg`:

```omega
let arch: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "hardware" });
```

## Module layout

- `x86_64/x86_64.omg` — `[copy]` register value types (`M128i`, `M128`, `M128d`, `M256i`, `M256`, `M256d`, `M512i`, `M512`, `M512d`), constructors, zero-cost register/lane views, and checked-slice memory bridges (`mm_loadu_*`, `mm_storeu_*`, `mm256_loadu_*`, `mm512_loadu_*`).
- `x86_64/sse2.omg` — Architectural baseline x86-64 SSE2 128-bit integer, bitwise, shift, unpack/pack/shuffle, and binary32/binary64 floating-point operations.
- `x86_64/ssse3.omg` — SSSE3 instructions (`requires |x86_64|::cpu_supports(|x86_64|::Feature::Ssse3)`).
- `x86_64/sse4_1.omg` — SSE4.1 instructions (`requires |x86_64|::cpu_supports(|x86_64|::Feature::Sse4_1)`).
- `x86_64/sse4_2.omg` — SSE4.2 instructions (`requires |x86_64|::cpu_supports(|x86_64|::Feature::Sse4_2)`).
- `x86_64/avx.omg` — AVX 256-bit floating-point instructions (`requires |x86_64|::cpu_supports(|x86_64|::Feature::Avx)`).
- `x86_64/avx2.omg` — AVX2 256-bit integer, shuffle, permute, unpack/pack, and float conversion instructions (`requires |x86_64|::cpu_supports(|x86_64|::Feature::Avx2)`).
- `x86_64/fma.omg` — FMA3 128-bit and 256-bit fused multiply-add instructions (`requires |x86_64|::cpu_supports(|x86_64|::Feature::Fma)` / `Avx2 && Fma`).
- `x86_64/avx512.omg` — AVX-512F 512-bit vector instructions (`requires |x86_64|::cpu_supports(|x86_64|::Feature::Avx512f)`).
- `x86_64/pclmulqdq.omg` — PCLMULQDQ carryless polynomial multiply instructions (`requires |x86_64|::cpu_supports(|x86_64|::Feature::Pclmulqdq)`).
- `x86_64/f16c.omg` — F16C half-precision float conversion instructions (`requires |x86_64|::cpu_supports(|x86_64|::Feature::F16c)`).

## CPU-feature contracts

Every optional extension wrapper declares its exact `requires |x86_64|::cpu_supports(|x86_64|::Feature::<Extension>)` precondition per [CPU-feature obligations](../../../../wiki/spec/language/assembly.md#cpu-feature-obligations). Callers discharge that obligation via:

- A runtime `transition |x86_64|::cpu_supports(|x86_64|::Feature::<Extension>)` branch,
- Forwarding `requires |x86_64|::cpu_supports(...)` in the caller's own contract, or
- Setting `CpuFeaturePolicy::Guaranteed` on the target row in `build.omg`.
