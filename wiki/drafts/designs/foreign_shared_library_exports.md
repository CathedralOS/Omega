# Foreign shared-library exports and relocatable static data

PR `#7724` added an environment-variable-gated Windows DLL mode (`OMEGA_WINDOWS_DLL`) to `image-pe`, `image-emission`, and `psi-to-native/driver/image` so a CLAP audio plugin could load on Windows. That path is a temporary shortcut that bypasses Build, Terminal Psi, and `FinalImage`, and hardcodes CLAP's `clap_entry` struct layout inside the PE emitter. This design defines the generic, target-neutral mechanism that replaces it across Windows PE, Linux ELF, and macOS Mach-O.

**Purpose and deletion condition.** Guide the implementation slices that replace `#7724` with Build-declared foreign shared-library exports, relocatable static data records, and declared static storage. Promote the ratified rules to [component_publication.md](../../spec/build/component_publication.md) and [foreign_bindings.md](../../spec/build/foreign_bindings.md), then delete this draft once `PeImageKind::PluginDll` and `OMEGA_WINDOWS_DLL*` are removed.

## Why `#7724` must be replaced

PR `#7724` introduced four structural shortcuts that violate the compiler's stage boundaries and cannot scale to other plugin formats (such as VST3) or non-Windows targets:

1. **Environment variables hijack executable emission.** `emit_pe_executable` reads `OMEGA_WINDOWS_DLL`, `OMEGA_WINDOWS_DLL_NAME`, and `OMEGA_WINDOWS_DLL_EXPORTS` to switch into `PeImageKind::PluginDll` instead of routing a Build-declared shared library through `emit_pe_shared_component` (`source-rust/subsystems/compiler/psi-to-native/pipeline/15_objects-to-image/image-pe/src/lib.rs:148-171`).
2. **Process-global side-channel across stages.** `driver/image/mod.rs:30-47` populates a global `PLUGIN_MACHINE_NAMES` `OnceLock<Mutex<HashMap>>` in `image-pe` (`lib.rs:101-120`) so PE emission can match suffix strings against terminal machine names. Stage 15 must consume `FinalImage`, not process-global state populated by the driver.
3. **Hardcoded mutable BSS slab.** `PeImageKind::PluginDll` unconditionally allocates a fixed 4 KiB `.omglob` section and exports it as `__omega_globals`, disconnected from any declared storage or synchronization contract.
4. **Plugin-format-specific `.rdata` synthesis.** When `OMEGA_WINDOWS_DLL=clap`, `image-pe` synthesizes a hardcoded 40-byte `clap_entry` struct in `.rdata` containing relocated pointers to `clap_init`, `clap_deinit`, and `clap_get_factory` (`lib.rs:262-290`).

## Fit with existing Omega contracts

Omega already defines both sides of native boundaries, except for foreign-facing shared-library exports:

- **Foreign imports and function tables:** `Build::bind_native::<Requirement>(builder, target, ForeignBinding::DllImport { ... })` and `FunctionFieldBinding` ([foreign_bindings.md](../../spec/build/foreign_bindings.md)).
- **Boundary ABI shapes and calling plans:** public aggregates, pointers, callbacks, and calling conventions ([boundary_shapes.md](../../spec/build/boundary_shapes.md), [calling_plans.md](../../spec/build/calling_plans.md)).
- **External roots:** admission, liveness, and synchronization obligations for entry points invoked without an Omega caller ([external_roots.md](../../spec/build/external_roots.md)).
- **Shared-library containers:** `Build::export_provider::<Slot, Provider>(b)` ([provider_selection.md](../../spec/build/provider_selection.md#independent-library-exports-and-owned-providers), [component_publication.md](../../spec/build/component_publication.md)) and stage 15's existing emitters (`emit_pe_shared_component`, `emit_elf_shared_component`, `emit_macho_shared_component` dispatched in `image-emission/src/object/component_shared_image.rs`).

Today, `Build::export_provider` only covers Omega-to-Omega component slots (function-only exports keyed by a 32-byte slot commitment). Foreign hosts (DAWs, C/C++ applications, OS plugin loaders) instead resolve **named C-ABI functions** and **named static data symbols** from a DLL, `.so`, or `.dylib`.

## Generic replacement

Three target-neutral capabilities replace all four `#7724` shortcuts without adding any plugin-format knowledge to the compiler.

### 1. Build-declared foreign shared-library exports

A `build.omg` selects a shared-library product output and explicitly declares its exported symbols using designated product references—the same inert-reference mechanism already used by `Build::bind_native` and `Build::export_provider`, never string-matching over mangled names.

Each foreign export entry names:
- the exact product declaration (a machine or a static data declaration),
- the exact exported foreign symbol bytes (validated non-empty, NUL-free, unique within the image), and
- for a machine, its boundary calling policy (defaulting to the target's foreign C-ABI policy when bound as a foreign export, checked against [boundary_shapes.md](../../spec/build/boundary_shapes.md)).

The selection flows strictly down the pipeline:

| Stage | Responsibility |
| --- | --- |
| Build (`build.omg`) | Records output container kind, library name, and explicit foreign export intents in the normalized Build plan. |
| Source-to-Psi / Terminal Psi | Resolves each designated declaration, checks boundary ABI shape and external-root obligations, and pins exported functions and static data as roots. |
| Native planning & objects | Emits inbound entry bridges for exported functions where needed and lowers exported static data with ordinary relocations. |
| `FinalImage` | Carries an explicit `exports` table (symbol handle, exported symbol name, optional Omega component slot commitment) covering `.text`, `.rdata`, `.data`, and `.bss`. |
| Stage 15 (`image-pe`, `image-elf`, `image-macho`) | Emits the container's native export table (PE `IMAGE_EXPORT_DIRECTORY`, ELF `.dynsym`/`.gnu.hash`, Mach-O export trie) from `FinalImage.exports` through the existing shared-component emitters. |

### 2. Relocatable static data records

Foreign plugin ABIs frequently expose a single read-only descriptor struct whose fields include pointers to exported or internal C-ABI functions (for example, CLAP's `clap_entry`). Rather than synthesizing that struct in `image-pe`, Omega source declares an ordinary immutable static record with a closed public layout whose fields may hold:

- constant scalars and fixed byte arrays,
- addresses of static functions with checked foreign-compatible calling plans, and
- addresses of other static data declarations.

Native lowering places the record's bytes in `.rdata` (or `.data.rel.ro` on ELF / `__DATA_CONST,__const` on Mach-O when it contains pointer relocations) and emits ordinary base relocations:

- **Windows PE:** `IMAGE_REL_BASED_DIR64` entries in `.reloc` referencing each pointer field's RVA.
- **Linux ELF:** `R_X86_64_RELATIVE` / `R_AARCH64_RELATIVE` entries in `.rela.dyn`.
- **macOS Mach-O:** chained fixups / rebase records in `__LINKEDIT`.

Export directory emission accepts any complete emitted symbol in `.text`, `.rdata`, `.data`, or `.bss`, so exporting `clap_entry` uses the exact same mechanism as exporting a function.

### 3. Declared static storage instead of `.omglob`

When a shared library holds process-lifetime mutable state (such as plugin state initialized on host load and torn down on unload), that state must come from an authored static storage declaration sized by the compiler from its type and placed in ordinary `.data`/`.bss`.

- Its concurrency and thread-safety obligations follow [external_roots.md](../../spec/build/external_roots.md#admission-and-removal) and [concurrency.md](../../spec/language/concurrency.md) rather than an unchecked raw address slab.
- The compiler never invents a fixed 4 KiB `.omglob` section or a synthetic `__omega_globals` export.

## Illustrative examples (not yet ratified syntax)

Both CLAP and VST3 reduce to plain Omega declarations and ordinary Build export rows:

- **CLAP plugin:** declares `clap_init`, `clap_deinit`, and `clap_get_factory` with the target's C calling policy, declares a `C`-layout immutable static `clap_entry` record holding the version integers and pointers to those three functions, and exports `clap_entry` in `build.omg`.
- **VST3 plugin:** declares `GetPluginFactory`, `InitDll`, and `ExitDll` with the target's C calling policy and exports those three functions in `build.omg`—no `.rdata` descriptor needed.

Neither plugin format requires any format-specific code in `image-pe`, `image-elf`, or `image-macho`.

## Implementation slices and `#7724` retirement

1. **Slice 1 (this design):** Record the generic architecture and track `#7724`'s structural violations in [OWNER_CODE_CONCERNS.md](../../../OWNER_CODE_CONCERNS.md).
2. **Slice 2 (Stage 15 & `FinalImage` generalization):** Allow shared-component emitters (`image-pe`, `image-elf`, `image-macho`) to export symbols from `.text`, `.rdata`, `.data`, and `.bss` using explicit `FinalImage` export descriptors, and support base relocations on `.rdata`/`.data` pointer fields uniformly across all three formats.
3. **Slice 3 (Build & Terminal Psi foreign export surface):** Add the ratified Build shared-library export API, pin exported functions and static data as external roots in Terminal Psi, and route foreign shared libraries through `emit_component_shared_image` (or its generalized sibling) instead of `emit_pe_executable`.
4. **Slice 4 (Relocatable static records, static storage, and deletion of `#7724`):** Lower authored relocatable static records and compiler-sized `.data`/`.bss` storage, pin the behavior with a focused positive/negative test pair (valid function + relocatable data-struct export vs. invalid non-ABI signature or missing symbol), and delete `PeImageKind::PluginDll`, `PLUGIN_MACHINE_NAMES`, `OMEGA_WINDOWS_DLL*`, `export_directory_bytes_raw`, `.omglob`, and the `clap` branch.

## Open decisions for owner ratification

Tracked in [OWNER_QUESTIONS.md](../../../OWNER_QUESTIONS.md#1-foreign-shared-library-exports-and-relocatable-static-data-foreign-shared-library-exports). Before Slice 3 lands, Zac or Jarod should confirm two surface details:

1. **Build spelling for foreign shared libraries:** Whether foreign exports use a dedicated `BuildProduct::SharedLibrary { name }` plus `Build::export_native::<Decl>(plan, target, "symbol")`, or extend `BuildProduct::Package` / `Build::export_provider` with an explicit foreign-ABI export mode.
2. **Authored static data & mutable state surface:** The exact source spelling for relocatable immutable static records and for process-lifetime mutable static storage under [concurrency.md](../../spec/language/concurrency.md) when called from foreign-managed threads (such as DAW audio threads).
