# WebAssembly (`wasm32`) target plan

**Purpose:** Define the architecture and phased implementation plan to make WebAssembly (`wasm32`) a genuine, self-hosting-clean build target in Omega (`omega build --target wasm32_wasi build.omg` and `wasm32_freestanding`).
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

## Open owner decisions

Confirm these before starting implementation:

1. **Initial target profiles:** Start with `wasm32_wasi` (WASI Preview 1 for headless `wasmtime` CLI/I/O execution and CI Wasm/Psi testing) plus `wasm32_freestanding` (pure exported functions + host imports for browser and embedded hosts), or go straight to WASI Preview 2 / Component Model?
2. **Pointer width:** Start with `wasm32` (4-byte pointers, universal browser and WASI support, requires a 32-bit layout audit) or `wasm64`?
3. **MVP fail-closed scope:** Confirm that `asm` blocks, hardware/interrupt reach, stackful fixed activations (`park`/`step`), and OS threads reject at Stage 01 admission on `wasm32` until Wasm Stack Switching and Wasm Threads are added in a later phase.

## Implementation phases

### Phase 1: Target profile, catalog, and Stage 01 admission

Wire `wasm32` into Omega's target model so `build.omg` recognizes and validates it.

1. **Foundation and target catalog:**
   - Add `Architecture::Wasm32` and `ObjectFormat::Wasm` in [`native_call.rs`](../../../source-rust/subsystems/compiler/foundation/language-core/src/native/native_call.rs).
   - Add `TargetProfile::Wasm32Wasi` (and `TargetProfile::Wasm32Freestanding`), `ProgramEntryCallingConvention::Wasm32`, and `ProgramEntryPhysicalContractPackage::Wasm32Wasi` in [`target_profile.rs`](../../../source-rust/subsystems/compiler/psi-to-native/targets/target/src/target_profile.rs).
   - Define `NativeTarget` geometry for `wasm32`: `pointer_size = 4`, `pointer_alignment = 4`, little-endian, 64 KiB linear-memory pages.
2. **Bundled system target package:**
   - Add `source/library/system/targets/wasm32_wasi.omg` and `source/library/system/targets/wasm32_wasi/`:
     - `calling.omg` — Wasm scalar (`i32`/`i64`/`f32`/`f64`) and aggregate linear-memory calling policy.
     - `entry.omg` — `Wasm32WasiProcessEntry` (`_start() -> ()`, exit via WASI `proc_exit`).
3. **Spec updates:**
   - Document `wasm32_wasi` and `wasm32_freestanding` in [build configuration](../../spec/build/configuration.md) and [entry roots](../../spec/build/entry_roots.md).
4. **Fail-closed admission:**
   - Reject `asm` blocks, hardware/interrupt authority, stackful fixed activations, and OS threads at Stage 01 when targeting `wasm32`.
   - Verify `omega build --check --target wasm32_wasi` admits valid programs and refuses unsupported features with clear diagnostics.

### Phase 2: 32-bit layout, ABI, and pointer-width audit

`wasm32` is Omega's first 32-bit target. Audit and remove hidden 64-bit assumptions before emitting code.

1. **Layout and runtime ABI:**
   - Verify [`targets/layout`](../../../source-rust/subsystems/compiler/psi-to-native/targets/layout/src/lib.rs) computes 4-byte pointers and the target's exact fat-descriptor layout (explicitly decide and pin whether slice/extent lengths are 4 bytes or 8 bytes on `wasm32`).
   - Audit `targets/calling-conventions` and `source-to-psi` `data_layout_queries` for hardcoded 8-byte pointer assumptions.
2. **Bundled library audit:**
   - Check `source/library/core/` (`ptr.omg`, `extent.omg`, `slice.omg`) and `source/library/allocation/` for implicit 64-bit address assumptions.
3. **Unit tests:**
   - Add layout and ABI tests comparing `wasm32` against `linux_x86_64` for structs, tagged unions, slices, views, and `size_of::<Ptr<T>>()`.

### Phase 3: Post-Stage-02 Wasm lowering and `.wasm` emission

Build the Wasm lowering and binary-emission backend consuming Stage 02's `VerifiedPsiOptimizationInput`.

1. **Linear memory and shadow stack:**
   - Reserve static data (constants, string literals, dispatch metadata) and a downward-growing shadow stack tracked by mutable Wasm global `$__stack_pointer` (`i32`).
   - Keep non-address-taken scalars in typed Wasm locals (`i32`, `i64`, `f32`, `f64`); spill only address-taken locals, aggregates, and views to the shadow stack frame.
2. **Structured control-flow reconstruction:**
   - Convert Stage 02 CFG basic blocks (loops, early returns, multi-way `transition` / `match` branches) into valid Wasm structured control flow (`block`, `loop`, `if`/`else`, `br`, `br_if`, `br_table`) via Relooper or Stackifier.
3. **Operation lowering:**
   - Integer arithmetic (signed/unsigned, checked/trapping/wrapping/saturating), bitwise ops, shifts, comparisons, casts.
   - IEEE-754 `f32`/`f64` operations matching Psi NaN and trapping-truncation semantics.
   - Loads/stores, field and index projections, tagged-union discriminants, bulk memory (`memory.copy`, `memory.fill`).
   - `Trap` and `Abort` lowered to Wasm `unreachable`.
   - Direct calls (`call`), indirect calls and dynamic dispatch (`some` packages, machine values) via `funcref` `table` + `call_indirect`.
   - Explicit affine cleanup edges and restoration windows from Stage 02.
4. **Deterministic `.wasm` binary emitter:**
   - Emit canonical sections: Type, Import, Function, Table, Memory, Global, Export, Start (optional), Element, Code, Data, and optional Name custom section.
   - Expose the same emitter for both `omega build --target wasm32_wasi` and saved-`.psi` realization.

### Phase 4: WASI and host provider bindings

Connect Omega's provider slots to Wasm imports and exports so real programs can run I/O and host calls.

1. **Import/export binding mechanism:**
   - Map admitted `ForeignBinding` / provider slots to typed Wasm `(import "<module>" "<field>" (func ...))` entries and `Build::export_provider` / `Build::export_native` to Wasm `(export "<name>" (func ...))`.
   - Enforce Omega's provider-slot admission and authority rules at build time; emit no ambient imports.
2. **`wasm32_wasi` providers (`source/library/system/targets/wasm32_wasi/`):**
   - Process exit: `wasi_snapshot_preview1::proc_exit`.
   - Console (`stdout`/`stderr`): `fd_write`.
   - Arguments: `args_sizes_get`, `args_get`.
   - Clock: `clock_time_get`.
   - Filesystem (WASI preopens): `path_open`, `fd_read`, `fd_write`, `fd_close`, `fd_seek`, `fd_prestat_get`, `fd_prestat_dir_name`, `fd_readdir`.
   - Allocator backing: `memory.grow` for `omega::allocation`.
3. **`wasm32_freestanding` / browser exports:**
   - Support library/component exports with caller-supplied host imports and no WASI dependency.

### Phase 5: Validation, Wasm/Psi differential testing, and CI

Prove Wasm/Psi agreement under Omega's [comparison contract](../../spec/build/testing.md#comparing-native-and-psi-tests).

1. **Binary validation:** Validate every emitted `.wasm` module at emission time in compiler tests so malformed bytecode fails immediately.
2. **Differential runner (`wasmtime`):** Integrate `wasmtime` into `omega build --compare-tests` and `mbx xtask sample-gate` for `--target wasm32_wasi`, comparing exit code, stdout, stderr, and declared outputs independently against Psi.
3. **Coverage and negative twins:** Exercise arithmetic, trapping overflow, floats, structs/sums/views, generics, dynamic dispatch, affine cleanup, allocation, console, args, clock, and filesystem, alongside negative twins for `asm` refusal, hardware-authority refusal, and traps matching Psi faults.
4. **Cross-platform CI:** Run the `wasm32_wasi` qualification check on any host OS via `wasmtime`.

### Phase 6: Post-completion extensions

- **WASI Preview 2 / Component Model (WIT):** Map Omega boundary traits and provider slots to WIT interfaces and Canonical ABI.
- **Wasm SIMD (`v128`):** Lower `source/library/system/simd` portable vectors to Wasm `v128`.
- **Wasm Stack Switching / Asyncify:** Support stackful fixed activations (`park`/`step`) and `suspends` on Wasm.
- **Wasm Threads (`shared` memory + atomics):** Support `omega::system::thread` and `wait_wake`.
- **`wasm64` (`memory64`):** Extend the same backend with 8-byte pointers and `i64` memory indices.

## Verification milestones

| Milestone | Proof of completion |
| --- | --- |
| **M1: Target admitted** | `omega build --check --target wasm32_wasi` succeeds on a pure-compute program and rejects x86 `asm` with a target diagnostic. |
| **M2: First `.wasm` runs** | Pure-compute Omega program emits valid `.wasm` and returns the exact exit code under `wasmtime` matching Psi. |
| **M3: Console, alloc, dispatch** | Programs using stdout, `memory.grow` allocation, structs/sums, views, and dynamic dispatch pass Wasm/Psi agreement. |
| **M4: Full WASI and samples** | Portable/CLI samples pass `mbx xtask sample-gate` on `wasm32_wasi` (args, console, clock, filesystem), plus a `wasm32_freestanding` export smoke test. |
