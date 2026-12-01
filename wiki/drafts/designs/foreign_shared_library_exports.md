# Foreign shared-library exports and relocatable immutable data

PR `#7724` added an environment-variable-gated Windows DLL mode (`OMEGA_WINDOWS_DLL`) to `image-pe`, `image-emission`, and `psi-to-native/driver/image` so a CLAP audio plugin could load on Windows. That path is a temporary shortcut that bypasses Build, Terminal Psi, and `FinalImage`, allocates a hardcoded `.omglob` slab, and hardcodes CLAP's `clap_entry` struct layout inside the PE emitter. This implementation plan guides replacing `#7724` under the ratified [`foreign-shared-library-exports`](../../spec/build/foreign_bindings.md#foreign-shared-library-exports) specification across Windows PE, Linux ELF, and macOS Mach-O.

**Purpose and deletion condition.** Guide the implementation slices that replace `#7724` under [foreign_bindings.md](../../spec/build/foreign_bindings.md#foreign-shared-library-exports), [declarations.md](../../spec/build/declarations.md#project-role), [private_callbacks.md](../../spec/build/private_callbacks.md#plan-and-occurrence-validation), and [component_publication.md](../../spec/build/component_publication.md#selection-and-component-closure). Delete this plan once `PeImageKind::PluginDll`, `PLUGIN_MACHINE_NAMES`, `OMEGA_WINDOWS_DLL*`, `export_directory_bytes_raw`, `.omglob`, and the `clap` branch are removed.

## Why `#7724` must be replaced

PR `#7724` introduced four structural shortcuts that violate the compiler's stage boundaries and cannot scale to other plugin formats (such as VST3) or non-Windows targets:

1. **Environment variables hijack executable emission.** `emit_pe_executable` reads `OMEGA_WINDOWS_DLL`, `OMEGA_WINDOWS_DLL_NAME`, and `OMEGA_WINDOWS_DLL_EXPORTS` to switch into `PeImageKind::PluginDll` instead of routing a Build-declared shared library through `emit_pe_shared_component` (`source-rust/subsystems/compiler/psi-to-native/pipeline/15_objects-to-image/image-pe/src/lib.rs:148-171`).
2. **Process-global side-channel across stages.** `driver/image/mod.rs:30-47` populates a global `PLUGIN_MACHINE_NAMES` `OnceLock<Mutex<HashMap>>` in `image-pe` (`lib.rs:101-120`) so PE emission can match suffix strings against terminal machine names. Stage 15 must consume `FinalImage`, not process-global state populated by the driver.
3. **Hardcoded mutable BSS slab.** `PeImageKind::PluginDll` unconditionally allocates a fixed 4 KiB `.omglob` section and exports it as `__omega_globals`, violating Omega's ban on ambient mutable `static` ([constants.md](../../spec/language/constants.md#materialization)).
4. **Plugin-format-specific `.rdata` synthesis.** When `OMEGA_WINDOWS_DLL=clap`, `image-pe` synthesizes a hardcoded 40-byte `clap_entry` struct in `.rdata` containing relocated pointers to `clap_init`, `clap_deinit`, and `clap_get_factory` (`lib.rs:262-290`).

## Ratified mechanism

Two target-neutral mechanisms replace all four `#7724` shortcuts without adding plugin-format knowledge or mutable globals to the compiler.

### 1. `BuildProduct::SharedLibrary` and typed `Build::export_native`

A `build.omg` selects `BuildProduct::SharedLibrary { name }` and records each target-keyed foreign export with `Build::export_native`, mirroring `Build::bind_native`:

- The Omega operand is an exact designated product reference (a boundary-contract function or an immutable `CLayout<T>` / `LayoutStorage` data declaration), never a string or mangled-name match.
- The foreign operand is a closed typed `ForeignExport` locator (`PeByName`, `PeByOrdinal`, `ElfVersioned`, or `MachOSymbol`) with fixed `[u8; N]` wire bytes and an optional target section override.
- Exported functions bind a boundary requirement that owns the inbound `CallingPolicy`, ABI shape ([boundary_shapes.md](../../spec/build/boundary_shapes.md)), C-safe crash boundary (`crashes none` or explicit boundary abort), and [external-root](../../spec/build/external_roots.md) admission.

The selection flows strictly down the pipeline:

| Stage | Responsibility |
| --- | --- |
| Build (`build.omg`) | Records `BuildProduct::SharedLibrary { name }` and target-keyed `Build::export_native` intents in the normalized Build plan. |
| Source-to-Psi / Terminal Psi | Resolves each designated declaration, checks boundary ABI shape and external-root obligations, and pins exported functions, exported data, and bound static callback slots as roots. |
| Native planning & objects | Emits inbound entry bridges for exported functions and lowers exported immutable `CLayout` / `LayoutStorage` data with base relocations for `PrivateCallbackSlot` fields. |
| `FinalImage` | Carries an explicit `exports` table (symbol handle, exported symbol name, optional Omega component slot commitment) covering `.text` and read-only/relro/custom data sections. |
| Stage 15 (`image-pe`, `image-elf`, `image-macho`) | Emits the container's native export table (PE `IMAGE_EXPORT_DIRECTORY`, ELF `.dynsym`/`.gnu.hash`, Mach-O export trie) from `FinalImage.exports` through the existing shared-component emitters. |

### 2. Exported `CLayout` / `LayoutStorage` records with build-time `PrivateCallbackSlot` relocations

Foreign plugin ABIs frequently expose a read-only descriptor struct whose fields include pointers to C-ABI functions (for example, CLAP's `clap_entry`). Instead of synthesizing that struct in `image-pe` or adding a `static` keyword:

- Source authors an ordinary immutable `CLayout<T>` or `LayoutStorage<T, Policy>` declaration whose function-pointer fields use [`PrivateCallbackSlot`](../../spec/build/private_callbacks.md#declared-native-destinations).
- `Build::export_native` evaluates the declaration, emits its bytes into the target's read-only/relro section (`.rdata` on PE, `.data.rel.ro` on ELF, `__DATA_CONST,__const` on Mach-O) or the Build-selected target section, fills each `PrivateCallbackSlot` with an ordinary base relocation (`IMAGE_REL_BASED_DIR64`, `R_X86_64_RELATIVE` / `R_AARCH64_RELATIVE`, or Mach-O chained fixups), and pins each bound callback as a process-lifetime external root.
- **No ambient mutable `static`:** Per-instance state travels through the foreign API's context pointer (`plugin_data`, COM `this`) or explicitly provisioned capabilities. `.omglob` and `__omega_globals` are deleted with `#7724`.

## Illustrative examples

Both CLAP and VST3 reduce to plain Omega declarations and ordinary `build.omg` export rows:

- **CLAP plugin:** declares `clap_init`, `clap_deinit`, and `clap_get_factory` satisfying C calling-policy boundary requirements, declares an immutable `LayoutStorage` `CLAP_ENTRY` record with `PrivateCallbackSlot` fields for those three callbacks, and binds `Build::export_native` to `ForeignExport::PeByName { export: "clap_entry" }` (and ELF/Mach-O equivalents).
- **VST3 plugin:** declares `GetPluginFactory`, `InitDll`, and `ExitDll` satisfying C calling-policy boundary requirements and exports those three functions through `Build::export_native`—no `.rdata` descriptor needed.

Neither plugin format requires any format-specific code in `image-pe`, `image-elf`, or `image-macho`.

## Implementation slices and `#7724` retirement

1. **Slice 1 (Stage 15 & `FinalImage` generalization):** Allow shared-component emitters (`image-pe`, `image-elf`, `image-macho`) to export symbols from `.text` and data sections using explicit `FinalImage` export descriptors, and support base relocations on `.rdata` / `.data.rel.ro` / `__DATA_CONST` pointer fields uniformly across all three formats.
2. **Slice 2 (Build & Terminal Psi foreign export surface):** Implement `BuildProduct::SharedLibrary` and `Build::export_native` with typed `ForeignExport` locators (including optional target section placement), pin exported functions and immutable data as external roots in Terminal Psi, and route foreign shared libraries through `emit_component_shared_image` (or its generalized sibling) instead of `emit_pe_executable`.
3. **Slice 3 (Build-time `PrivateCallbackSlot` relocation emission and deletion of `#7724`):** Emit base relocations for `PrivateCallbackSlot` fields in exported immutable `LayoutStorage` records, pin the behavior with a focused positive/negative test pair (valid function + relocatable descriptor export vs. non-ABI signature, crashing export, or duplicate symbol), and delete `PeImageKind::PluginDll`, `PLUGIN_MACHINE_NAMES`, `OMEGA_WINDOWS_DLL*`, `export_directory_bytes_raw`, `.omglob`, and the `clap` branch.

