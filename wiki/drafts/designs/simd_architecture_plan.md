# SIMD architecture and enactment plan

**Purpose:** Define a three-layer SIMD architecture for Omega—real target instructions in checked `asm`, thin per-architecture libraries, and a portable `omega::hardware::simd` library—plus a phased plan and win condition reaching API parity with Rust's portable and per-platform SIMD while surpassing Rust on safety and ergonomics.
**Deletion condition:** Delete this plan once all three layers ship, the legacy pseudo-mnemonics and embedded DSP kernels are removed from `assembly_packed_integer.omg`, and [fixed-width SIMD values](../../spec/language/simd.md) documents the settled portable and per-architecture contracts.

Omega's current SIMD stack hides invented pseudo-instructions and entire codec/DSP kernels behind `asm { ... }` blocks, exposes an uneven 128-bit-only library in `omega::hardware::simd`, and offers no per-architecture vector libraries. That shape leaks performance for ISA-specific algorithms, blocks multi-width workloads that dispatch across 16-, 32-, and 64-byte vectors, and conflicts with Omega's [checked assembly](../../spec/language/assembly.md) contract.

This plan replaces that ad-hoc stack with three clean layers:

1. **Layer 0 — Compiler `asm` catalog:** Real target ISA vector instructions (x86-64 SSE/AVX2/AVX-512/FMA/PCLMULQDQ and AArch64 NEON/DOTPROD/PMULL/SVE) with compiler-checked operand types, target feature requirements, and Psi execution semantics. No pseudo-mnemonics and no hardcoded multi-step kernels.
2. **Layer 1 — Per-architecture libraries (`omega::hardware::x86_64`, `omega::hardware::aarch64`, ...):** Intel-intrinsics / Arm-ACLE level modules over Layer 0 at API parity with Rust's `core::arch` SIMD modules—mostly 1-to-1 instruction wrappers plus small ISA-level ergonomics (zero-cost register casts, constructors, flag-to-`bool` wrappers, checked-slice load/store bridges) and zero `unsafe`. Authors squeezing peak performance or writing ISA-specific kernels call these directly and wire them at a higher domain boundary with [provider selection](../../spec/build/provider_selection.md).
3. **Layer 2 — Portable SIMD (`omega::hardware::simd`):** A small, orthogonal library at API parity with Rust's `std::simd` (`Lanes<Element, LANE_COUNT>` / `Simd<Element, LANE_COUNT>` and `Mask<MaskElement, LANE_COUNT>` across 128-, 256-, and 512-bit widths, plus a target-native-width bulk helper) built *entirely* on Layer 1 through per-target providers, with zero blessed compiler intrinsics.

```mermaid
flowchart TD
    App["Application / Codec / Scanner"]
    App -->|"Portable hot loops (80-90% peak)"| L2["Layer 2: omega::hardware::simd (std::simd parity + native-width loop helper)"]
    App -->|"Domain-level Build::select_provider (peak / ISA-unique)"| L1["Layer 1: Per-arch libraries (x86_64, aarch64 — core::arch parity, safe)"]
    L2 -->|"Target provider bindings"| L1
    L1 -->|"Checked asm { ... } + ISA ergonomics"| L0["Layer 0: Compiler ISA asm catalog (real opcodes, CPU features, Psi semantics)"]
```

## Audit of Omega's current SIMD stack

At revision `1fe28bbe35ddd`, Omega's SIMD surface is benchmark-shaped rather than general-purpose:

- **`source/library/hardware/simd/` is lopsided and 128-bit only.**
  - [`simd.omg`](../../../source/library/hardware/simd/simd.omg) defines `Lanes<Element, const LANE_COUNT: u64> { values: [Element; LANE_COUNT] }` without `[copy]`, forcing every operation to borrow `@Lanes`, and places a codec-specific `Rows4x4` struct beside the core type.
  - [`f32x4.omg`](../../../source/library/hardware/simd/f32x4.omg) exposes only six operations (`load`, `store`, `add`, `sub`, `mul`, `fma`)—missing division, `sqrt`, `min`/`max`, `abs`, comparisons, shuffles, `f64`, and 256/512-bit widths.
  - [`u32x4.omg`](../../../source/library/hardware/simd/u32x4.omg), [`u8x16.omg`](../../../source/library/hardware/simd/u8x16.omg), [`i16x8.omg`](../../../source/library/hardware/simd/i16x8.omg), and [`transpose.omg`](../../../source/library/hardware/simd/transpose.omg) mix general primitives with codec, crypto, and ARM-shaped helpers (`udot_u8x16`, `rounding_shift_right_arithmetic_i32x4`, `clmul_step`, `deinterleave3_u8x16`, `interleave4_u8x8`, `widen_dup_u8x4`, `transpose4x4_pair`).
- **[`assembly_packed_integer.omg`](../../../source/library/core/hardware/assembly_packed_integer.omg) disguises compiler intrinsics and full DSP kernels as `asm` instructions.**
  - It declares pseudo-x86 mnemonics that no x86-64 CPU implements (`vdeinterleave3_u8x16`, `vinterleave4_u8x8`, `vconcat_u8x8`, `vudot`, `vsrshrd`, `vpabsdiffw`, `vclmul_step`, `vwiden_dup_u8x4_i16x8`, `vpmovzxbw_low4`, `vpackuswb_u8x16`, `vload_le_u32x4`) alongside type-duplicated bitwise names (`vpand`, `vpand_u8x16`, `vpand_u32x4`).
  - Lines 334–392 bake entire application kernels into the sealed intrinsic catalog ([`sealed_intrinsics.rs`](../../../source-rust/subsystems/compiler/foundation/language-core/src/catalogs/sealed_intrinsics/sealed_intrinsics.rs)): `vdot1_f32x64` (clamped ring-buffer dot product), `vdot4_f32_1024_2048` (1024×2048 four-lag dot product), `vstepup_f32x64` (Levinson-Durbin LPC step-up), and `vsincdot2_f32x8` (an 8-tap windowed-sinc dual-row audio resampler over a 4096-sample ring buffer and 2056-entry sinc table).
- **Existing callers are small, so migration cost is low.** Only [`tools/bench/runtime/simd/main.omg`](../../../tools/bench/runtime/simd/main.omg), two self-tests (`backend_x64_emit_test.omg`, `lang_float_simd_test.omg`), and two compiler fixtures call `hardware/simd/` today.

## Evidence from a real production SIMD user (Squalr)

To ground the API in real workloads rather than synthetic microbenchmarks, we audited Squalr (`squalr_workspace`), a production Rust memory and pointer scanner built on nightly `std::simd` across 15 vector modules.

What Squalr actually needs from portable SIMD:

- **Runtime-dispatched vector widths (16, 32, and 64 bytes).** Squalr detects AVX-512 (64B), AVX2/AVX (32B), SSE2–SSE4.2 (16B), and AArch64 NEON (16B) at startup and instantiates its aligned scanner, overlapping scanner, and linear pointer-search kernel (`Simd<u32, 16>` / `Simd<u64, 8>`) across 16-, 32-, and 64-byte vectors. Omega's 128-bit-only library cannot express this today.
- **Unaligned typed loads from raw byte slices.** Nearly every scan step reads a typed vector (`u8`–`u64`, `i8`–`i64`, `f32`, `f64`) at arbitrary byte offsets inside a page buffer.
- **Complete comparison suite and first-class masks.** Squalr compares every integer and float width with `eq`, `ne`, `lt`, `le`, `gt`, `ge`, combines masks with `&`, `|`, `^`, `!`, fast-skips empty/full chunks via `.all()` / `.any()`, extracts dense bitmasks via `.to_bitmask() -> u64` for sparse hit iteration, and converts masks into byte vectors.
- **Float tolerance, endianness, shifts, and bitcasts.** Float scans compute `|current - target| <= tolerance` (`abs` + `sub` + `le`). Big-endian target scans call vector `swap_bytes` on 16/32/64-bit lanes. Overlapping unaligned window scans shift vector elements left/right with zero fill. Byte-pattern scans bitcast between same-width vector types (`Simd<u8, BYTE_WIDTH>` ↔ `Simd<Element, LANE_COUNT>`).

Where Rust's `std::simd` forced Squalr into boilerplate and `unsafe`:

1. **Unaligned loads and bitcasts required `unsafe`.** Squalr drops into `unsafe { ptr::read_unaligned(...) }` and `unsafe { ptr::copy_nonoverlapping(...) }` just to load `[Element; LANE_COUNT]` from a byte slice, bitcast vectors, or reinterpret a `Mask` as bytes.
2. **Dual const generics polluted every signature.** Because Rust lacks stable const-generic arithmetic, Squalr passes *both* byte width `BYTE_WIDTH` and lane count `LANE_COUNT` (`<const BYTE_WIDTH: usize, const LANE_COUNT: usize>`) with custom `VectorLaneCount<BYTE_WIDTH>` trait bounds everywhere.
3. **Missing shift-with-zero-fill forced an 8-arm match.** `std::simd` provides `rotate_elements_left` but not zero-filling shifts, so Squalr wrote an 8-arm `match` over compile-time rotation constants plus a scalar zeroing tail loop.
4. **Nightly-only instability.** Squalr's portable SIMD depends on `#![feature(portable_simd)]`, while any drop down to `core::arch` requires `unsafe` on every single intrinsic call and `#[cfg]` / `#[target_feature]` scaffolding.

## Target three-layer architecture

### Layer 0: Compiler ISA `asm` catalog

The compiler owns exact hardware instruction contracts, not algorithms.

- **Real instructions only.** Every vector instruction in the x86-64 and AArch64 catalogs maps 1-to-1 to a real hardware instruction with its architectural mnemonic and operand widths (for example, x86-64 `vpaddw`, `vpshufb`, `vpmovmskb`, `vfmadd213ps`, `vpclmulqdq`, `vpermq`; AArch64 `add.8h`, `tbl.16b`, `ld3.16b`, `st4.16b`, `udot.4s`, `srshr.4s`, `pmull.1q`).
- **Checked target feature requirements.** Each instruction declares the CPU feature it requires (such as `sse2`, `ssse3`, `sse4_1`, `avx2`, `fma`, `avx512f`, `avx512bw`, `pclmulqdq`, `neon`, `dotprod`, `pmull`) as an ordinary guarded `Trap` route on `!|<isa>|::cpu_supports(|<isa>|::Feature::<Extension>)` ([CPU-feature obligations](../../spec/language/assembly.md#cpu-feature-obligations)). The checker discharges that obligation via `requires`, a runtime `transition` on `|<isa>|::cpu_supports(...)`, or the target row's 3-state [target CPU feature policy](../../spec/build/configuration.md#target-cpu-feature-policies) (`Runtime` default, `Guaranteed`, or `Disabled`).
- **Exact Psi semantics.** Every catalog instruction defines deterministic lane-level semantics for Psi interpretation so `omega run` and native executables agree on every vector test without maintaining duplicate scalar fallback bodies.
- **Value-type vector registers.** `Lanes<Element, const LANE_COUNT: u64>` gains `[copy]` semantics and native register promotion in `psi-to-code` so passing and returning `Lanes<Element, LANE_COUNT>` by value stays in XMM/YMM/ZMM or V0–V31 registers instead of round-tripping through stack pointers.
- **Wasm `v128` compatibility.** Keep portable lowering compatible with the [`wasm32` target plan](wasm_target_plan.md) so `v128` target providers plug into the same Layer 1/Layer 2 boundary.

### Layer 1: Per-architecture libraries (`core::arch` parity, safe)

Provide Intel-intrinsics / Arm-ACLE level per-architecture modules (for example `omega::hardware::x86_64` and `omega::hardware::aarch64`) written in ordinary Omega over Layer 0 `asm { ... }` blocks:

- **Coverage at parity with Rust `core::arch::{x86_64, aarch64}`:**
  - **x86-64:** SSE2, SSE3, SSSE3, SSE4.1, SSE4.2, AVX, AVX2, FMA, AVX-512F/BW/DQ/VL, and PCLMULQDQ/AES/SHA vector instructions over explicit 128-, 256-, and 512-bit vector types.
  - **AArch64:** AdvSIMD (NEON) 64-bit and 128-bit instructions—including multi-vector structure loads/stores (`ld2`/`ld3`/`ld4`, `st2`/`st3`/`st4`), table lookups (`tbl`/`tbx`), `udot`/`sdot`, rounding shifts (`srshr`/`urshr`), pairwise ops, and `pmull`—plus SVE groundwork where target profiles declare it.
- **Standard ISA-level ergonomics (matching the ~10–15% of `core::arch` that is not a single opcode):**
  - **Zero-instruction register/type views:** Bit-preserving register casts and lane splits/joins (the equivalent of x86 `_mm256_castps_si256` and Arm `vreinterpretq_*`, `vget_low_*`, `vget_high_*`, `vcombine_*`).
  - **Constructors and immediate builders:** Zero/splat/element-list constructors (`setzero`, `set1`, `set`) and compile-time shuffle-mask helpers (the equivalent of `_MM_SHUFFLE`).
  - **Operand-flip and flag-to-`bool` wrappers:** Small idioms such as x86 `cmplt` (swapping operands of `pcmpgt`) and `test_all_zeros -> bool` (`vptest` plus `ZF` extraction) so callers do not hand-write flag-branching `asm` blocks.
  - **Checked-slice load/store bridges:** Safe wrappers around unaligned, aligned, gather, and structure loads/stores (`vmovdqu`, `ld3`) over checked Omega slices (`requires buffer.length >= 32`) instead of raw addresses.
  - **Clear boundary:** Layer 1 stays strictly per-architecture—no cross-architecture types or dispatch (those live in Layer 2) and no domain kernels.
- **100% safe surface.** Because Layer 0 checks bounds, operand widths, alignment, and target feature requirements, calling `x86_64::vpshufb` or `aarch64::ld3_u8x16` requires no `unsafe` block and carries no UB footgun.
- **High-level provider binding for ISA-unique algorithms.** Algorithms whose best implementation differs structurally by ISA—such as `simdjson`-style `pclmulqdq` parsing, BLAKE3 compression, RGB24 planar deinterleaving (`ld3`/`st3`), CRC32, or codec DCT/resamplers—define a domain-level machine contract and bind x86-64, AArch64, and scalar/Psi implementations via `Build::select_provider` rather than pushing ISA-shaped intrinsics into portable `system::simd`.

### Layer 2: Portable SIMD (`omega::hardware::simd`, `std::simd` parity)

Rebuild `omega::hardware::simd` as a small, orthogonal, zero-magic library implemented *entirely* on Layer 1 through target providers:

- **Core types:**
  - `Lanes<Element, const LANE_COUNT: u64>` (with standard aliases `u8x16`, `u8x32`, `u8x64`, `i16x8`, `i16x16`, `i32x4`, `i32x8`, `u32x4`, `u32x8`, `u32x16`, `u64x2`, `u64x4`, `u64x8`, `f32x4`, `f32x8`, `f32x16`, `f64x2`, `f64x4`, `f64x8`, plus 64-bit sub-vectors where needed).
  - `Mask<MaskElement, const LANE_COUNT: u64>` representing per-lane truth values with exact lane count `LANE_COUNT`.
- **Operation set (parity with Rust `std::simd`):**
  - **Construction & access:** `splat`, `from_array`, `to_array`, `from_slice` / `load_unaligned` / `load_aligned`, `store_unaligned` / `store_aligned`, lane get/set, `load_or` / `load_or_default` (masked/partial tail loads without reading past slice bounds).
  - **Explicit integer arithmetic:** `wrapping_add`/`sub`/`mul`/`neg`, `saturating_add`/`sub`, `abs` (signed), `min`, `max`, `clamp`, bitwise `and`/`or`/`xor`/`not`/`and_not`, logical and arithmetic shifts (scalar and per-lane), `swap_bytes`, `reverse_bits`, `leading_zeros`, `trailing_zeros`, `count_ones`.
  - **Floating-point arithmetic:** IEEE-754 `add`, `sub`, `mul`, `div`, `neg`, `abs`, `sqrt`, `min`, `max`, `clamp`, `floor`, `ceil`, `round`, `trunc`, explicit `mul_add` (`fma`), `is_nan`, `is_finite`, `is_sign_negative`.
  - **Comparisons & masks:** `eq`, `ne`, `lt`, `le`, `gt`, `ge` returning `Mask<MaskElement, LANE_COUNT>`; mask bitwise `and`/`or`/`xor`/`not`; `Mask::all`, `Mask::any`, `Mask::to_bitmask -> u64`, `Mask::from_bitmask`, `Mask::select(true_vec, false_vec)`, `Mask::to_bytes`.
  - **Lane movement & conversions:** `swizzle` (compile-time index shuffle), `swizzle_dyn` (runtime table lookup, lowering to `vpshufb`/`tbl`), `interleave` / `deinterleave` (2-way), `rotate_elements_left`/`right`, `shift_elements_left`/`right` (zero-filling), `concat` / `split`, widening/narrowing/saturating casts, float↔int casts, and same-width `bitcast`.
  - **Horizontal reductions:** `reduce_sum`, `reduce_product`, `reduce_min`, `reduce_max`, `reduce_and`, `reduce_or`, `reduce_xor`.
- **Native-width bulk helper (Highway / `pulp` pattern):** Provide a small dispatch helper that picks the widest supported vector width (16, 32, or 64 bytes) for the active target/runtime CPU features and invokes a generic vector kernel over bulk chunks plus scalar tail—giving Squalr-style scanners portable AVX-512/AVX2/SSE/NEON scaling without manual per-width wiring.
- **No domain leakage:** Move `Rows4x4`, `transpose4x4`, `clmul_step`, 3- and 4-channel pixel interleave, and all DSP/audio kernels (`vstepup`, `vsincdot2`, `vdot4`) out of `omega::hardware::simd` and out of the compiler catalog into their owning libraries/benchmarks.

## Where Omega can beat Rust

Reaching parity with Rust's `std::simd` + `core::arch` is the baseline. Omega's checked assembly, proof system, and Build model let it do strictly better in six concrete ways:

1. **Zero `unsafe` for per-architecture SIMD.** Rust marks every `core::arch` intrinsic `unsafe` because rustc cannot check CPU feature availability or memory bounds on intrinsics. Omega's Layer 0 checks both statically or through runtime feature witnesses, so hand-tuned AVX2/AVX-512/NEON code stays completely safe.
2. **Zero `unsafe` unaligned loads, bitcasts, and mask conversions.** Checked slice extent proofs (`requires source.length >= LANE_COUNT * size_of::<Element>()`) replace Squalr's `ptr::read_unaligned` and `copy_nonoverlapping` calls; compile-time byte-size equality makes `bitcast` and `Mask::to_bytes` safe value operations.
3. **No dual `<BYTE_WIDTH, LANE_COUNT>` const-generic boilerplate.** Omega's dependent const expressions allow parameterizing a scanner by byte width `BYTE_WIDTH` alone and deriving lane count `BYTE_WIDTH / size_of::<Element>()` directly—eliminating Rust's `<const BYTE_WIDTH: usize, const LANE_COUNT: usize>` duplication and `LaneCount<BYTE_WIDTH>: SupportedLaneCount` trait plumbing.
4. **First-class zero-filling element shifts.** Providing `shift_elements_left`/`right` directly eliminates the `rotate` + scalar-zeroing workaround Squalr had to maintain.
5. **Clean provider selection and deterministic Psi/native checking.** `Build::select_provider` replaces `#[cfg(target_arch = ...)]` macro trees, and Layer 0's Psi catalog semantics let developers test x86-64 and AArch64 vector algorithms deterministically under `omega run`—unlike Rust's Miri, which rejects most `core::arch` intrinsics.
6. **Honest arithmetic policies.** Rust's `std::simd` silently wraps on `+`/`-`/`*` even in debug builds, contradicting Rust scalar integers. Omega's portable SIMD keeps explicit `wrapping_*` and `saturating_*` names and explicit `fma` (never silent FP contraction), matching [numeric values](../../spec/language/numeric_values.md).

## Phased enactment plan

### Phase 1: Value-type vectors and CPU-feature contracts
- Make `Lanes<Element, const LANE_COUNT: u64>` a `[copy]` type and ensure `psi-to-code` promotes `Lanes` values (16, 32, and 64 bytes) into XMM/YMM/ZMM (x86-64) and V0–V31 (AArch64) registers across calls and loops without stack round-trips.
- Wire target CPU-feature requirements (`sse2`, `ssse3`, `sse4_1`, `avx2`, `fma`, `avx512f`, `avx512bw`, `pclmulqdq`, `neon`, `dotprod`, `pmull`) through Layer 0 instruction contracts per [CPU-feature obligations](../../spec/language/assembly.md#cpu-feature-obligations) and [target CPU feature policies](../../spec/build/configuration.md#target-cpu-feature-policies) (`|<isa>|::cpu_supports(|<isa>|::Feature::...)`, guarded `Trap` routes, and 3-state `Runtime`/`Guaranteed`/`Disabled` Build policies).
- Keep `source-rust/` and `source/subsystems/compiler/` aligned on the same Layer 0 instruction catalog and feature rules.

### Phase 2: Real ISA `asm` catalog and Layer 1 per-architecture libraries
- Populate real x86-64 (SSE2 through AVX-512 + FMA + PCLMULQDQ) and AArch64 (NEON + DOTPROD + PMULL) vector instructions in the compiler `asm` catalog with matching Psi interpreter semantics and native encoders.
- Implement `omega::hardware::x86_64` and `omega::hardware::aarch64` over Layer 0 (direct instruction wrappers plus standard ISA-level constructors, register views, flag-to-`bool` wrappers, and checked-slice load/store bridges), reaching API parity with Rust's `core::arch::{x86_64, aarch64}` vector modules.
- Add positive/negative tests verifying that missing target features are refused at compile time and that every catalog instruction achieves Psi/native agreement on x86-64 and AArch64 hosts.

### Phase 3: Portable `omega::hardware::simd` at `std::simd` parity
- Implement `Lanes<Element, LANE_COUNT>` (128-, 256-, and 512-bit integer and float types) and `Mask<MaskElement, LANE_COUNT>` in `source/library/hardware/simd/` strictly over Layer 1 target providers (plus Wasm `v128` provider hooks).
- Implement the full `std::simd`-parity operation matrix (loads/stores, comparisons, masks with `.all()`/`.any()`/`.to_bitmask()`, integer/float arithmetic, `swap_bytes`, `swizzle`/`swizzle_dyn`, `shift_elements_left`/`right`, `rotate_elements`, reductions, widening/narrowing casts, `bitcast`).
- Add the native-width bulk dispatch helper so portable kernels automatically scale across 16-, 32-, and 64-byte hardware widths.

### Phase 4: Migrate callers and validate against a real workload
- Move `Rows4x4`, `transpose4x4`, and codec/DSP kernels out of `omega::hardware::simd` and into their owning libraries or benchmark code, expressed via Layer 1/Layer 2.
- Port `tools/bench/runtime/simd/` to the new Layer 1 and Layer 2 APIs and verify native throughput matches or beats the pre-migration baseline on x86-64 and AArch64.
- Implement a representative Squalr-style aligned + overlapping + pointer-scan benchmark/test across 16-, 32-, and 64-byte vectors in safe Omega to prove ergonomic and performance parity with the Rust implementation.

### Phase 5: Retire legacy pseudo-mnemonics and update the spec
- Delete all invented pseudo-mnemonics (`vdeinterleave3_u8x16`, `vudot`, `vsrshrd`, `vclmul_step`, `vpabsdiffw`, etc.) and embedded DSP kernels (`vdot1_f32x64`, `vdot4_f32_1024_2048`, `vstepup_f32x64`, `vsincdot2_f32x8`) from [`assembly_packed_integer.omg`](../../../source/library/core/hardware/assembly_packed_integer.omg) and [`sealed_intrinsics.rs`](../../../source-rust/subsystems/compiler/foundation/language-core/src/catalogs/sealed_intrinsics/sealed_intrinsics.rs).
- Update [`wiki/spec/language/simd.md`](../../spec/language/simd.md) to document the three-layer contract, register-value `Lanes`/`Mask` semantics, and portable vs. per-architecture boundaries, then delete this draft.

## Win condition

This effort is complete when all six criteria pass:

1. **Per-architecture parity without `unsafe`:** `omega::hardware::x86_64` and `omega::hardware::aarch64` cover the vector instruction surface of Rust's `core::arch::{x86_64, aarch64}` (SSE2–AVX-512/FMA/PCLMULQDQ and NEON/DOTPROD/PMULL), enforce CPU-feature requirements through the checker, and require zero `unsafe` blocks.
2. **Portable parity with `std::simd`:** `omega::hardware::simd` covers the `std::simd` `Simd<Element, LANE_COUNT>` and `Mask<MaskElement, LANE_COUNT>` surface across 16-, 32-, and 64-byte widths for all integer (`u8`–`u64`, `i8`–`i64`) and float (`f32`, `f64`) lane types, implemented purely on Layer 1 providers with zero compiler-blessed portable intrinsics.
3. **Zero legacy shortcuts:** `assembly_packed_integer.omg` and `sealed_intrinsics.rs` contain zero invented pseudo-mnemonics and zero hardcoded codec/DSP kernels (`vstepup_f32x64`, `vsincdot2_f32x8`, `vdot4_f32_1024_2048`, `vdeinterleave3_u8x16`, and peers are deleted).
4. **Real-world application proof:** Squalr's aligned, overlapping, big-endian, float-tolerance, and 64-byte pointer-scan kernels can be expressed cleanly in safe Omega using `omega::hardware::simd` (with zero `unsafe`, single-parameter width dispatch, and first-class zero-filling element shifts).
5. **Psi/native agreement and negative checking:** Every Layer 0 instruction, Layer 1 wrapper, and Layer 2 operation agrees between Psi interpretation and native execution on hosted x86-64 and AArch64 targets, and negative twins confirm that out-of-bounds loads, invalid lane indexes, and missing CPU features are refused.
6. **Zero throughput regression:** `tools/bench/runtime/simd/` achieves parity or better native throughput against the pre-migration baseline on both x86-64 and AArch64, proving that removing pseudo-mnemonics and stack-borrowed `Lanes` does not regress generated machine code.
