# WebAssembly (`wasm32`) target plan

**Purpose:** Define the architecture and single-pass, straight-line implementation plan to make WebAssembly (`wasm32`) a complete, self-hosting-clean build target in Omega (`omega build --target wasm32_wasi build.omg` and `wasm32_freestanding`).
**Deletion condition:** Delete this plan once `wasm32_wasi` and `wasm32_freestanding` are implemented, documented in `wiki/spec/build/`, and verified in CI with Wasm/Psi agreement.

## Why WebAssembly must be a genuine build target

WebAssembly cannot be solved permanently by either an interpreter shortcut or a targetless converter:

- **Compiling the Psi interpreter to Wasm is a self-hosting dead end.** It works only while the interpreter is written in Rust. Once Omega is self-hosted (with the Psi interpreter written in Omega), compiling that interpreter to Wasm requires an Omega-to-Wasm backend first.
- **A standalone `psi2wasm` converter without a target profile is incomplete.** Psi is target-neutral, so `wasm32` still needs a validated target package for 32-bit pointer/alignment layouts (`size_of`, `align_of`), Wasm/WASI/host provider selection in `build.omg`, and target-specific entry contracts (`_start` or exported functions).

Making WebAssembly a first-class build target fits Omega's multi-target architecture directly: concrete targets come from validated target packages rather than a hardcoded compiler enum ([build configuration](../../spec/build/configuration.md#exact-target-requests)), Psi compiles once across all targets, and Omega's explicit [provider slots](../../spec/build/component_publication.md#provider-slots-and-era-entry) map directly to typed Wasm imports and exports.

## Architecture: branch after Stage 02

In [`psi-to-native`](../../../source-rust/subsystems/compiler/psi-to-native/README.md):

- **Stages 01–02** (`01_admitted-native-inputs-to-target-bound-program` and `02_target-bound-program-to-abstract-operations`) are ISA-independent. They admit the authorized Psi artifact, bind providers and entry contracts, and lower checked Psi into abstract operations.
- **Stages 04–15** are a register-machine pipeline: instruction selection, register allocation, frame/installation binding, machine encoding, text placement, and ELF/Mach-O/PE image emission.

WebAssembly is a structured-control-flow stack machine with typed locals, linear memory, typed imports/exports, and a single `.wasm` module container. It has no physical registers, no register allocator, and no ELF/Mach-O/PE linker.

```mermaid
flowchart LR
    Source["Source (.omg)"] --> S2P["source-to-psi (00–07)"]
    S2P --> Psi["Canonical Psi (.psi)"]
    Psi --> S01["Stage 01: Admit and Bind Target"]
    S01 --> S02["Stage 02: Abstract Operations"]
    S02 --> Native["Stages 04–15 (x86_64 / aarch64 to ELF/Mach-O/PE)"]
    S02 --> Wasm["Wasm Backend (CFG Structuring -> Stack/Local Lowering -> .wasm Emitter)"]
```

Branching Wasm after Stage 02 reuses the entire frontend, lowered-form checker, proof engine, Build evaluation, and provider admission while keeping Wasm lowering small and independent of register allocation. Because `source/subsystems/compiler/` shares this same numbered phase architecture (`00_admit`..`03_emit`, with `source-rust/` acting as the 1:1 differential oracle), the Wasm target belongs to the Omega-written product compiler as well—never as a Rust-only host shortcut. The same post-Stage-02 backend can also serve a standalone `psi2wasm` entry point over saved `.psi` artifacts.

## Target rules and boundaries

- **Target profiles:** `wasm32_wasi` (WASI Preview 1 for headless `wasmtime` CLI/I/O execution and CI Wasm/Psi testing) and `wasm32_freestanding` (pure exported functions + host imports for browser and embedded hosts, no WASI assumed).
- **Pointer width:** `wasm32` (`pointer_size = 4`, `pointer_alignment = 4`, little-endian, 64 KiB linear-memory pages).
- **Wrong-target inline `asm` and hardware authority:** Rejected at Stage 01 backend admission on `wasm32`, the same way x86-64 rejects AArch64 `asm` and vice versa.
- **No deferred MVP stubs for portable Omega features:** Fixed activations (`park`/`step`), `suspends`, portable SIMD (`v128`), and atomics/`wait_wake` are lowered straight through in the same pass rather than stubbed or punted to a later phase.
  - **Why fixed activations (`park`/`step`) use a different lowering on Wasm:** This is a call-stack visibility constraint, not a threading limitation. On x86-64/ARM64, fixed activations swap the hardware stack pointer (`rsp`/`sp`) into the caller's byte view; in WebAssembly, the call stack is opaque and unaddressable to Wasm code. Lowering suspending machines to explicit linear-memory state-machine frames inside the caller's byte view makes `park`/`step` work in core Wasm 1.0 with no runtime stack-switching extension required.

## Single-pass draft PR execution

Build the complete `wasm32` target straight through on one draft PR and land once structural validation and `wasmtime` Wasm/Psi tests are green.

### 1. Target profile, catalog, and Stage 01 admission

- Add `Architecture::Wasm32` and `ObjectFormat::Wasm` in [`native_call.rs`](../../../source-rust/subsystems/compiler/foundation/language-core/src/native/native_call.rs).
- Add `TargetProfile::Wasm32Wasi`, `TargetProfile::Wasm32Freestanding`, `ProgramEntryCallingConvention::Wasm32`, and `ProgramEntryPhysicalContractPackage::Wasm32Wasi` in [`target_profile.rs`](../../../source-rust/subsystems/compiler/psi-to-native/targets/target/src/target_profile.rs).
- Add `source/library/system/targets/wasm32_wasi.omg` and `source/library/system/targets/wasm32_wasi/` (`calling.omg`, `entry.omg` with `_start() -> ()` and WASI `proc_exit`).
- Reject wrong-target `asm` (x86-64/AArch64) and raw hardware/interrupt authority at Stage 01 admission on `wasm32`.
- Document `wasm32_wasi` and `wasm32_freestanding` in [build configuration](../../spec/build/configuration.md) and [entry roots](../../spec/build/entry_roots.md).

### 2. 32-bit layout and pointer-width audit

- Verify [`targets/layout`](../../../source-rust/subsystems/compiler/psi-to-native/targets/layout/src/lib.rs) computes 4-byte pointers and the target's exact fat-descriptor layout on `wasm32`.
- Audit `targets/calling-conventions`, `source-to-psi` `data_layout_queries`, `source/library/core/` (`ptr.omg`, `extent.omg`, `slice.omg`), and `source/library/allocation/` for hardcoded 8-byte pointer assumptions.
- Add unit tests comparing `wasm32` vs. `linux_x86_64` layouts for structs, tagged unions, slices, views, and `size_of::<Ptr<T>>()`.

### 3. Post-Stage-02 Wasm lowering and `.wasm` emission

- **Linear memory and shadow stack:** Static data region (constants, literals, dispatch metadata) + downward-growing shadow stack tracked by mutable global `$__stack_pointer` (`i32`). Keep non-address-taken scalars in typed Wasm locals (`i32`, `i64`, `f32`, `f64`, `v128`); spill address-taken locals, aggregates, and views to the shadow stack.
- **Structured control flow:** Convert Stage 02 CFG blocks (loops, early returns, `transition` / `match` branches) into valid Wasm `block`, `loop`, `if`/`else`, `br`, `br_if`, `br_table` via Relooper or Stackifier.
- **Complete operation lowering:**
  - Signed/unsigned/trapping/wrapping/saturating integer ops, IEEE-754 `f32`/`f64` matching Psi NaN and trapping-truncation semantics, loads/stores, projections, tagged-union discriminants, bulk memory (`memory.copy`, `memory.fill`), and `Trap`/`Abort` → `unreachable`.
  - Direct `call`, indirect `call_indirect` via `funcref` `table` for dynamic dispatch (`some` packages, machine values), and explicit affine cleanup edges.
  - **Fixed activations (`park`/`step`) & `suspends`:** Lower suspending machines and their live state across suspension points into explicit linear-memory state-machine frames laid out inside the caller's byte view, so `prepare` / `step` / typed replies work in core Wasm 1.0.
  - **SIMD (`v128`):** Lower `source/library/system/simd` portable vectors to Wasm `v128` instructions.
  - **Atomics & `wait_wake`:** Lower atomic ops and `wait_wake` to Wasm `memory.atomic.*` / `memory.atomic.wait32` / `memory.atomic.notify` when shared memory is enabled.
- **Deterministic `.wasm` emitter:** Emit canonical Type, Import, Function, Table, Memory, Global, Export, Start (optional), Element, Code, Data, and optional Name sections. Wire the emitter to both `omega build --target wasm32_wasi` and saved-`.psi` realization.

### 4. WASI and freestanding host provider bindings

- Map admitted `ForeignBinding` / provider slots to typed Wasm `(import "<module>" "<field>" (func ...))` entries and `Build::export_provider` / `Build::export_native` to Wasm `(export "<name>" (func ...))` with no ambient imports.
- Implement `wasm32_wasi` providers in `source/library/system/targets/wasm32_wasi/`:
  - Process exit (`proc_exit`), console stdout/stderr (`fd_write`), arguments (`args_sizes_get`, `args_get`), clock (`clock_time_get`), filesystem preopens (`path_open`, `fd_read`, `fd_write`, `fd_close`, `fd_seek`, `fd_prestat_get`, `fd_prestat_dir_name`, `fd_readdir`), and allocator backing (`memory.grow`).
- Support `wasm32_freestanding` library/component exports with caller-supplied host imports and no WASI dependency.

### 5. Validation, Wasm/Psi differential testing, and CI

- Validate every emitted `.wasm` module structurally at emission time in compiler tests.
- Integrate `wasmtime` into `omega build --compare-tests` and `mbx xtask sample-gate` for `--target wasm32_wasi`, verifying exit code, stdout, stderr, and declared outputs independently against Psi ([comparison contract](../../spec/build/testing.md#comparing-native-and-psi-tests)).
- Pin positive and negative twins across arithmetic, trapping overflow, floats, structs/sums/views, generics, dynamic dispatch, affine cleanup, fixed activations (`park`/`step`), SIMD, allocation, console, args, clock, filesystem, wrong-target `asm` refusal, and hardware-authority refusal.
- Add a cross-platform `wasm32_wasi` CI verification job via `wasmtime`.

## Definition of done (draft PR exit criteria)

1. `omega build --check --target wasm32_wasi` admits valid programs and refuses wrong-target `asm` and raw hardware authority.
2. Emitted `.wasm` modules pass structural Wasm validation.
3. Full language coverage (arithmetic, traps, floats, structs/sums/views, dynamic dispatch, fixed activations, SIMD, `memory.grow` allocation) and portable WASI samples (args, console, clock, filesystem) pass Wasm/Psi agreement under `wasmtime`, alongside a `wasm32_freestanding` export smoke test.
