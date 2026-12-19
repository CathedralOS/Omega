# `omega::hardware::aarch64` — Layer 1 AArch64 SIMD library

Safe, 1-to-1 per-architecture SIMD wrappers over Omega's checked Layer 0 AArch64 `asm` instruction catalog, organized by ISA extension with zero `Unsafe`.

Select the bundled `hardware` package in `build.omg`:

```omega
let arch: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "hardware" });
```

## Module layout

- `aarch64/aarch64.omg` — `[copy]` 64-bit (`D`) and 128-bit (`Q`) register value types (`Uint8x8`, `Int8x8`, `Uint16x4`, `Int16x4`, `Uint32x2`, `Int32x2`, `Uint64x1`, `Int64x1`, `Float32x2`, `Float64x1`, `Uint8x16`, `Int8x16`, `Uint16x8`, `Int16x8`, `Uint32x4`, `Int32x4`, `Uint64x2`, `Int64x2`, `Float32x4`, `Float64x2`), multi-vector structure types (`Uint8x16x3`, `Uint8x16x4`, `Uint8x8x4`), zero-cost register casts (`vreinterpretq_*`), lane splits and joins (`vget_low_*`, `vget_high_*`, `vcombine_*`), constructors (`vdup_n_*`, `vdupq_n_*`), and checked-slice memory bridges (`vld1*`, `vst1*`, `vld3q_u8`, `vst3q_u8`, `vld4q_u8`, `vst4q_u8`, `vst4_u8`).
- `aarch64/neon.omg` — Architectural baseline AArch64 AdvSIMD (NEON) 64-bit and 128-bit integer, saturating/halving arithmetic, bitwise, shift, table-lookup (`vqtbl1q_u8`, `vqtbl2q_u8`), byte-extract (`vextq_u8`), zip/interleave, widening/narrowing, horizontal reduction, and IEEE-754 binary16/binary32/binary64 floating-point operations.
- `aarch64/dotprod.omg` — DotProd (`FEAT_DotProd`) 4-way 8-bit dot-product instructions (`requires |aarch64|::cpu_supports(|aarch64|::Feature::DotProd)`).
- `aarch64/pmull.omg` — PMULL (`FEAT_PMULL`) carryless polynomial multiply instructions (`requires |aarch64|::cpu_supports(|aarch64|::Feature::Pmull)`).

## CPU-feature contracts

AdvSIMD (`Feature::Neon`) is architectural baseline on all AArch64 targets (`linux_arm64`, `macos_arm64`, `windows_arm64`). Apple Silicon (`macos_arm64`) additionally guarantees `Feature::DotProd`, `Feature::Pmull`, and `Feature::Sha3` in its architectural baseline.

Every optional extension wrapper declares its exact `requires |aarch64|::cpu_supports(|aarch64|::Feature::<Extension>)` precondition per [CPU-feature obligations](../../../../wiki/spec/language/assembly.md#cpu-feature-obligations). Callers on `linux_arm64` and `windows_arm64` discharge that obligation via:

- A runtime `transition |aarch64|::cpu_supports(|aarch64|::Feature::<Extension>)` branch,
- Forwarding `requires |aarch64|::cpu_supports(...)` in the caller's own contract, or
- Setting `CpuFeaturePolicy::Guaranteed` on the target row in `build.omg`.
