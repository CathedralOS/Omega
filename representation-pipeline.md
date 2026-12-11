# Psi and Omega representation pipeline

**Psi compiles source files into a portable Psi program. Omega compiles that program for one target into a binary.** In an ordinary build, the driver passes **Published Psi** to Omega in memory; saving a `.psi` file is optional. Each numbered directory names the form it reads and the form it produces. Reuse the existing Rust crates. The Windows migration sequence recorded below used stages 01 through 18; the active Rust compiler uses source stages 00–07 and native stages 00–16. [Current source map](source-rust/subsystems/compiler/source-to-psi/README.md) · [Current native map](source-rust/subsystems/compiler/psi-to-native/README.md) When a stage refuses a program, it reports a diagnostic and stops that route.

## The rule for every compiler change

Record new architecture rules in this handoff during the migration. Review them with the owner at completion before promoting any into permanent repository instructions.

**Specification files are read-only during implementation.** Treat the spec as the answer key and record proposed clarifications here. Changing a spec file requires a separate, explicit owner request.

**One saved program, one file.** Ordinary builds pass Psi in memory. An explicit save writes one self-contained `.psi` file. Prove this on Windows by copying only that file into an empty directory and running a fresh process without access to the producer's source or cache, then inspecting, interpreting, and building it. With the same target inputs and permissions, compare the result and native binary against the in-memory build. Runtime permissions come from the receiving host. [Psi publication contract](wiki/spec/terminal-psi/product.md#publication-and-separate-consumption)

**A → B → C. The stage that produces C must run from B alone.** This applies to every adjacent pair of public stages in Psi and Omega. A stage may derive new facts from its input, but any earlier fact that affects meaning, target choices, diagnostics, work budget, permissions, or output bytes must travel in that input.

```text
A ── first transformation ──▶ B ── second transformation ──▶ C
```

**Example.** Suppose A owns an import that C needs. The first stage puts the import identity and proof data into B, and the second stage reads B. If the driver must remember the import and pass it alongside B, B is incomplete. Putting a driver callback inside B, or giving B a key that looks up the old program in a registry, breaks the rule in the same way. A stable ID pointing to a record stored inside B is fine. [Existing object handoff][object-side]

**When B lacks a needed fact**, trace that fact back to the first stage that can know it. If an earlier stage already knows it, pass that narrow fact and its origin through B. If it only becomes knowable later, defer the choice, reorder the work, or place the coupled operations under one public stage. Record the counterexample here before inventing a new path. An internal loop can stay inside one stage. Per-file streaming reuses buffers while each parser still receives only its file's tokens. At the Omega entrance, accept Published Psi, target inputs, and host permissions into the first form; every later stage follows the same adjacent-stage rule.

**What earns a checked box.** For each public stage, name the real caller that passes B and the implementation that produces C. Verify that earlier producers, driver state, registries, and callbacks are unreachable from that implementation. Test it with a legitimately produced B while keeping earlier producer services unavailable. Check the output or refusal against its fixture, and inspect the dependency graph and public API for bypasses. Compile-time visibility, dependency checks, and isolation tests catch different kinds of reach-around. Apply this rule on the in-memory path; isolation does not require serializing every stage.

**Folding code into a stage still requires proving its data flow.** Trace each production caller from the stage that establishes a fact to the stage that reads it. Require the immediately preceding stage's output at every call, including hosted entries, private callbacks, component exports, and foreign adapters. A fixed-width pass may forward its entry unchanged. Keep all migration changes inside existing crates. Moving code under a numbered directory only counts when its caller passes the preceding stage's output and the code reads what it needs from that output.

**Every public stage is independently testable.** Pass the stage a valid input and call its production function directly. Assert an output property this stage owns. For inputs the stage must reject, pin the reason and the affected record or operation. Carry source locations into diagnostics whenever they survive. Use an adjacent integration test to prove the normal caller forwards the output. Attribute inherited failures to the stage that actually detected them.

**Status · proposed migration, one implementation PR.** This draft covers the Rust reference compiler behind the CLI, with implementation checkpoints on one branch. The goal is two browsable pipelines joined by Published Psi (saved on disk as `.psi`). Four boundaries still need experiments before fixing directory names: resolution and typing, target lowering, where callable demand closes, and handler binding. The current-work table records verified Windows results; the integrated migration remains open. Exact stage splits are proposals pending those experiments. This file is a planning handoff. [Migration checklist](#migration-checklist) · [Laws learned from repairs](#architecture-laws-learned-from-repairs) · [Why the dependencies exist](#why-the-pipeline-reaches-back) · [Current work and next action](#current-work-and-next-action)

*judgment* marks a proposed design. *unverified* marks a property nobody has demonstrated yet. Source links point to `aa8030676ef2`, which includes #4030 and the authored-syntax change #4053. `045a2345054b` is the commit right before #4030 and supplies the old directory names. `main` was at `0b90bdbaaa6d` when this page was revised; that later commit changes only `checking/prove.rs`. [Source tree][current] · [Earlier Psi stages][old-psi] · [Earlier Omega stages][old-omega]

## Current work and next action

Keep this table up to date in the working copy after each checklist item, experiment, or coherent batch, including interrupted work. Check this table first when resuming.

| Field | Current entry |
| --- | --- |
| Objective | Two browsable pipelines (Psi and Omega) where each stage reads one form and produces one form. Source streams per file; Published Psi crosses in memory by default. |
| Phase | Stage 11 binds each full function body and passes it to the encoder. Layout carries execution facts and installation permissions to object construction, and image emission reads the finished object. |
| Branch and entry layout on Windows | Stage 12 produces branch encodings, stage 13 attaches alternatives to each function and instruction, stage 14 picks the short form, and stage 15 patches it after frame placement. Hosted entries, physical stack switches, private callbacks, component exports, and foreign adapters resolve their fields in stage 13, stay fixed-width through stage 14, and reach stage 16 as stage 15 fragments. Two source files moved from stage 15 to stage 13; the workspace still has 176 crates. |
| Windows evidence for this handoff | All 71 unit tests in the three layout crates passed (the manual scaling test stays ignored). Four compile-fail tests rejected callers that skipped a stage. Four native publication tests passed, including the linked callback and a replay rejecting a mismatched function list for branch alternatives. The encoding identity test bound all nine template fields. All-target Clippy passed for nine crates, the contract inventory passed, and the Windows CLI type-checked. |
| Exit and image handoff on Windows | Stage 12 binds each return, trap, call, and instruction to its encoded byte span, decoded footprint, and calling convention. Stage 13 forwards those records, stage 14 outputs final offsets and frames with those checks, and stage 15 verifies them and records register and machine effects per function and instruction. Stages 16 and 17 read that record for CPU state, installed faults, and temporary stack use. Explicit replay uses its separately retained original. |
| Exit and image evidence | All 11 exit tests passed, including rejecting a Linux convention on Windows' x86 register model. Four native publication tests passed; a weak reference expired after ordinary object construction and stayed alive with explicit replay. Image readback matched independently planned CPU effects in both modes. Six image tests passed for function-local register effects and stack accounting. Four compile-fail clients passed, including attempts to open the original instruction program from the exit checker's input or an ordinary object. All-target Clippy passed for eight crates, the Windows CLI type-checked, and the contract inventory covers 41 declarations in the relaxation API and 24 in placed-body readback. |
| Entry handoff on Windows | Stage 10 produces hosted, physical, private callback, component, and foreign entry recipes, and stage 11 binds them. Bound callbacks carry their machine ID and arrival bridge; bound foreign adapters carry their selected import and application ID. Stage 12 encodes them, stages 13–16 resolve fields, keep fixed widths, place fragments, and produce the object, and stage 17 consumes that object. Explicit bridge replay moved into the native driver with three existing files. The workspace has 176 crates. |
| Entry verification on Windows | Six compile-fail clients rejected a foreign producer, skipped binding, an extracted entry passed to relaxation, a raw plan at image emission, a bridge missing imports, and modified import parts. Four native publication tests passed. The sponsor test emitted an ELF adapter and checked its full ABI and application ID. Three foreign ABI checks and 14 ARM64 frame protocol tests passed. The Windows CLI type-checked, all-target Clippy passed for 12 crates, and the contract inventory covers 35 declarations in stage 11's binding API. The initial C run skipped Clang because it was outside PATH; the later branch-placement run used its Windows path. |
| ARM64 entry transfer | The Darwin ABI fixture copies a 4-byte value from stack offset 8 to internal slot offset 2. On Windows, the planner initially rejected this transfer; after carrying the exact offset, independent decoding caught missing scratch register effects. The planned op now accounts for the encoder's address register. All 23 bridge replay tests passed, including that fixture. |
| Function bodies on Windows | Previously, the driver passed a stage 10 body to stage 12 and held object publication separately until stage 15 finished. Stage 11 now produces a body containing its bound frame, facts, and installation permissions. Stage 12 checks those facts against its actual encoding. Stages 13–15 carry an opaque type parameter so they cannot inspect semantic fields. Placement checks the full encoded context and frame, stage 16 reads contracts from placed text, and stage 17 emits the object before the driver attaches any requested replay. |
| Function body evidence | Four Windows publication tests passed, covering substituted placement, replay from another program, and attaching a genuine replay after refusal. Eight compile-fail tests passed across encoding and layout, including passing a stage 10 body to stage 12 and reading semantic fields during placement. The Windows CLI type-checked, all-target Clippy passed for 15 packages, and the contract inventory passed. |
| Frame branch widening on Windows | When a prologue or epilogue moves a branch target, stage 15 checks the displacement field, scale, and reference offset from encoding, selects the next larger form for that instruction, shifts later fixups by the byte growth, and checks the resulting keys and widths. Eight frame tests and three field tests passed for x86 and ARM64, including signed reach limits and rejecting misaligned ARM targets. Four native publication tests and four C ABI tests passed. Windows ran real C retention, stack, float, and record calls with Clang 20.1.2 at C:/SoftwareDevelopmentKits/LLVM/bin/clang.exe. The Windows CLI and all-target Clippy for both changed crates passed. |
| Installed handler branches on Windows | The bound installation scope declares whether a body needs branch proof for a fatal handler. Encoding and layout carry that requirement to frame placement, which decodes each branch against its original edges, final frame offsets, register reads, and machine effects. The object carries checked instruction numbers, offsets, and branch bytes. Image fault analysis verifies each final byte range before accepting an instruction for the relative-branch fault check. Ordinary scalar objects omit this data and reject requests for it. Eight frame tests passed, including x86 and ARM64 single-bit edits and shortened functions. Four publication tests passed, the Windows CLI type-checked, and all-target Clippy passed for nine packages. A full installed fatal-handler image has not yet run on this revision. |
| Native replay on Windows | Target lowering produces an optional audit record alongside function facts; selection, allocation, frame planning, and binding forward it. When requested, stage 12 attaches original instructions to their encoding, stages 13–15 forward them to stage 16, and stage 17 reads audit inputs from that object. The compile report holds full rewrite, allocation, and layout records for each root, callback, and component, which the object verifier uses for explicit comparison. |
| Native replay evidence | The Windows CLI type-checked and all-target Clippy passed for 16 packages. Four native publication tests passed, including callback-to-root substitution and a second build with identical emitted ID. Seven compile-fail tests passed in image emission and machine code. The selected-allocation fixture rejected the high-pressure program's archive when checking the low-pressure program. The contract inventory passed and the component path type-checked; running a full component image with validators enabled remains open. |
| One request through native body compilation | Stages 08, 10, and 12 decide what to retain from the request carried on the body, and their public entry points take one stage input. Stage 12 returns one encoded program, stage 16 produces the object (retaining placement history only for requested audits), and stage 17 accepts that result. The driver passes no separate target, instruction archive, or retention switch at object emission; full allocation and layout records stay in the compile report. |
| Issued object evidence on Windows | Four native publication tests passed via the new entry point, covering ordinary builds, requested audits, a substituted private function, and separate builds with identical output. Five doc tests passed for stages 08, 10, and 12, and six passed in image emission and native artifact publication (including rejecting an object view created without stage 16's output). All-target Clippy passed for affected crates, the Windows CLI type-checked, and the contract inventory passed. |
| Binding, encoding and placement | Stage 11 verifies installation against the function's contracts and frame. Stage 12 checks those IDs against its encoded program (entry, work schedule, allocation manifest). Stages 13 and 14 carry the result and release it to placement only for the matching layout context and frame. Stage 15 passes ID, placed text, and frame readback directly to stage 16, retaining working frame application and resolved program only for requested audits. All four Windows native publication tests passed, confirming encoding release before ordinary object construction, retention for replay, and rejection of another program's frame application. Seven doc tests passed across encoding and placement, including clients attempting to open publication or recover layout from ordinary text. All-target Clippy passed for nine compiler packages. The boundary checker still reports the 33 dependency paths below. |
| Layout checks on Windows | On an audit request, stage 12 checks the frame prologue and epilogue against the bound frame. Stage 13 checks the baseline before shortening, stage 14 compares relaxed rows and branch targets against that baseline and allowed forms, and stage 15 checks final branch bits against the carried form. Independent object replay still verifies final layout via ISA decoding. Windows passed 24 relaxation tests, 30 placement tests (one existing test ignored), four physical-publication tests, and all-target Clippy for nine packages. Stage 15 has no production dependency on encoding input checks. The boundary checker still reports 28 paths from stages 12–15 into earlier forms and three consumers of stage 18. |
| Last verified result | At checkpoints `b3e3a5050325` and `dc5074c36110` on Windows, `omega --emit-psi saved/main.psi --target windows_x86_64 main.omg` wrote one 556,815-byte Psi file. After the producer exited and its source directory was deleted, fresh processes inspected the relocated file, ran both engines with exit 0, and built a 1,536-byte executable identical to the direct build and pinned Windows reference (SHA-256 `7ca15b52cf0df716aa82b7801b5440b3014b4f15ed7168b65674a36cfb21b2d6`). Missing host approval and a wrong manifest both failed. The host accepted the producer's manifest with no source directory, library path, or producer build directory. |
| Independent Windows consumer | Checkpoint `3e38c8ce40ff`. Built a standalone executable against the 120 local library crates required by `published-program` in a checkout with zero `.omg` files and no Psi source stages. A clean build exposed embedded library sources in shared catalogs and target entry IDs. The producer now checks exact library bytes, and the receiver compares revision hashes. The standalone binary rejected a substituted manifest and compiled the approved scalar Psi file into the exact reference PE above (exit 0, empty stdout/stderr). All nine bundled declaration tests passed, the target entry test reproduced all six target package fingerprints from source bytes, the codec test confirmed the manifest binds the exact publication section, and the dependency boundary check passed. |
| Publication after source release | Checkpoint `dc5074c36110`. On Windows, `publication_survives_releasing_the_typed_source_and_checker` checked `specialized_branch_selection_quiet_exit`, prepared its publication input, dropped the checker, verified the last typed-source owner was gone, published portable Psi, and matched its semantic ID with the checked module. Project-level source inspection can still retain a typed owner. |
| Earlier Windows Console comparison | At `dc5074c36110`, Windows compiled 237 source files into one 2,447,506-byte `console.psi` (manifest `3e803ace23f5c3c60b2dddd5b029757fe06f44904abf1b78df3747b146b9ddfa`). A fresh process running the saved program without the library refused before execution because it lacked Windows bindings for `WindowsConsoleIo::set_mode` and `write`. With both authored Build inputs, the direct source run passed provider selection and refused hosted `ProcessExitPrimitive` on Windows. The pinned compiler at `37b94b326af6` also exited 200 with byte-identical diagnostics (stderr SHA-256 `c70fd511ed64594c3f128fc1adf42a16b104a3d95dad3a4c4a4d1d20745bb880`). At that revision, specifying a target only compiled; today, [`omega run --target` interprets Psi for the selected target](wiki/spec/build/embedding.md#standalone-interpretation). |
| Windows process exit experiment | The Windows exit fixture returned 37 in both engines via kernel32 ExitProcess. Binding that import in a temporary stdlib copy in place of the Windows process-exit provider let unchanged Console source print `K\n` and exit 0 natively, while the interpreter refused boundary 6 (comparison exited 201). Inspecting the 2,446,490-byte artifact identified boundary 6 as `ProcessExit::exit_process`: the runtime had dropped the selected external leaf before computing interpreter needs. A focused test now preserves that choice, rejects registering it as an ordinary import or duplicate, and still requires separate process-domain permission. With that fix and the temporary library, the full run printed `K\n` and exited 0 in both engines. At that checkpoint the repo library picked its checked provider, whose core primitive lacked a Windows implementation. |
| Windows Console with the repository library | On Windows, unchanged `default_console_provider_reached` printed `K\n` with exit 0 in both native and Psi using both authored Build inputs. To interpret from the fixture directory, run `omega run --build-input build.omg --build-input main.omg main.omg`; verify native output by running the built executable. The selected stdlib provider still runs its checked body. The native compiler maps the authenticated core exit primitive to the Windows ABI and kernel32 ExitProcess, and Psi exits with the same status. The pinned reference refused this fixture before emission. |
| Source-free nonzero process exit | A 543,986-byte Psi file for the core primitive test (manifest `aaf6676d3c561dce1bd1defddb1b33a8c811d3d1dc34aec685ad1765d3d7dbd7`) gave native/Psi agreement on exit 7 in a fresh process after deleting source and library path. Its 1,536-byte PE also exited 7 (SHA-256 `21bd45d32fee28ca5de091af1e1ba1b7773a35cf32ba1340282e209666e4d1ad`). A substituted manifest failed before writing an image. |
| Dependency activation | On Windows, the Linux-target check accepted the dormant dependency and rejected the overflowing `bump` when checked directly or via a helper. Candidate diagnostics matched the pinned Windows reference after normalizing the temp directory path. The resolver now picks pending bodies from its own accepted file set, and whole-source and selected-file completion share the resolve-and-type loop. Four resolution handoff tests passed, including rejecting completion from another source. |
| Saved target-dependent arithmetic | `target_layout_derived_constant` produced a 571,520-byte Linux x86-64 Psi file on Windows (manifest `1514705295c260bb21cbf89c4db7567da2613d9e96e0f905668549a22145a2c2`). The old inspector rejected its arithmetic because the range reader omitted machine parameters from operand scalar types. Adding machine formals made the rebuilt inspector accept the exact bytes. Without the library, the receiver emitted a 65,536-byte ELF from the Linux file. A Windows publication of the same source exited 0 in both engines and built a 1,024-byte PE. Both binaries matched the pinned Windows compiler's direct output byte for byte (ELF compared on Windows). |
| One saved program for four targets | On Windows, the scalar call fixture saved one 557,032-byte Psi file for all four hosted targets (manifest `8b95148b9a41d1d94c2bdcb8239d5f14e3586970458b9de40d49bb328a42c80c`). After deleting source and library access, four fresh processes each built one executable matching both the direct build and pinned Windows reference byte for byte. The Windows binary and Psi interpreter both exited 0; Linux and macOS runs remain for later host triage. A separate save with an invalid entry errored and left the existing Psi file unchanged. |
| Independent consumer for all four targets | On Windows, a separately linked executable built against the native compiler consumed the saved scalar file without library access (120 local library deps, zero Psi source stages). All four images matched the pinned reference byte for byte, and the Windows binary exited 0. The same consumer produced the exit-7 PE above from another Psi file. A substituted manifest failed before writing. Saving both programs to one existing file errored, preserved its bytes, and marked neither as written. |
| Imports and private functions | The physical planner picks each body's import recipes, optional Windows helper, and private function references; encoding and placement carry them in the machine program. Object construction emits import and callback relocations and checks finished symbols against those bindings. The driver finishes root and private objects before image assembly. On Windows, the callback test checks an omitted import, a substituted import with the same count, and an omitted private function against the real object; the list test refuses its last private body before image assembly. A filesystem failure check on a real last object stays open. The image-emission crate still builds other object records, including byte-literal relocations. |
| Active item | Source and saved-program builds now receive evaluated native bindings and accepted package permissions in one installation tied to the artifact manifest and target. The Windows test `saved_program_uses_the_hosts_evaluated_native_binding` deleted the producer project, reopened its saved file, verified missing-binding refusal, supplied the evaluated installation, and ran the PE with exit 0. The saved-file CLI reads the host's selected application lock (or an empty installation if none is set) and checks the paired artifact and installation before reading permissions or boundary numbers. All-target Clippy passed on Windows for the 28 packages in the native stage move. Object emission now receives the target profile and entry machine; the checked private-RAM recipe carries its entry parameter so native emission compares it directly without copying the structural-type catalog. The old `installed_entry_storage/local` sample refused its `core::Access` import on both candidate and reference before reaching that check. Function placement still depends on earlier forms through physical program facts and installation input checks. |
| Windows host package bindings | Completed package Builds keep the full callable ID, checked service contract, target locator, and evaluation record, which the native compiler joins to reached requirements in the program. Package declaration and terminal permissions still come from the host. In a fresh Windows process, a native-only consumer reopened a 1-file process-ID program (manifest `1cd401e26cdb73491b30e5cf2677b37ac8c49334a9b70fcc82f554ae76488bd5`) with a fixture host's reviewed package record after deleting the producer project. The 1,536-byte PE exited 0 (SHA-256 `0f630a9ace9c83830b2bfbaf73a342626b6f4202fa9a64be523f9aab69e05575`). An empty installation, substituted host pin, and substituted manifest each failed before writing output. |
| Saved programs and the host package lock | The package reviewer now writes evaluated native binding records to the application lock. A Windows CLI build wired both saved-program commands to read a host-selected lock via `OMEGA_HOST_PACKAGE_LOCK` and pin its bytes via `OMEGA_HOST_PACKAGE_LOCK_SHA256` (checking the program manifest separately). Role permissions come from the root Product occurrence and bindings from its dependency graph; older locks lack native binding records. `reopened_program_uses_the_host_pinned_package_lock` passed in 72.98 s (publishing the process-ID program, reviewing its fixture package with `omega packages update`, deleting the producer, and compiling/running without the library—PE and both engines exited 0; missing installation or bad SHA-256 failed before image output; focused rerun took 84.77 s). The stock Console CLI stopped during explicit package review because full review checks unused declarations and refused stdlib `posix_errno` (whose boundary returns a provider-owned `&i32`), so Windows `K` did not run. A separate native-only receiver refused the first stock host record because its permission table used the reserved absent slot for a named op; permission constructors now start with the canonical empty table, verified by a focused round-trip test. |
| Target operations and explicit audits | Target lowering now publishes the instruction-selection plan and stores original operations there when a validator asks for them; ordinary lowering drops its working program before returning. The native driver forwards the optional archive to the object. The Windows physical publication regression compared ordinary vs. retained output and tested changed-literal refusal. |
| Native execution scope at object emission | The object keeps reached function and boundary IDs plus callback operation and application coordinates; earlier lowering keeps target selection, provider choices, and callback plans. Native image checks use those IDs to verify boundary coverage and float ops. Both Windows execution-scope tests passed (calls across blocks, dormant scalar work, target change effects on selected bodies). Callback integration and remaining placement deps stay open. |
| Reopened Console with reviewed bindings | On Windows, `a_completed_plain_binding_keeps_its_receipt_and_calling_identity` passed in 4,774.44 s: it closed the producer session, verified source state was released, reopened published bytes, applied reviewed host bindings, and ran the Windows executable, printing `A` and exiting 0. Separate CLI acceptance uses the original saved program printing `K` with a host-created package lock. |
| Entry planning and installed handlers | Physical program entries now receive measured handler stacks plus the one handler's checked function, inbound ABI, and parent installation (component exports and private callbacks use the same view). Entry planning cannot query other callbacks, helpers, or provider plans through that input. All-target Clippy passed for entry planner, installation verifier, and native compiler. The native compiler passes the target body and its accepted installations together to instruction selection. All three Windows physical publication tests passed; the crate dependency on installation input checks remains. |
| Physical planning and emission | Physical planning binds measured installations to prepared instructions and returns the framed body, those installations, and derived machine facts (for both root and private functions). The driver no longer inspects frames to rebuild stack usage, calls, CPU effects, storage, faults, or image refs; object checks can still compare those facts against retained instructions (including per-function temporary stack demands). The contract inventory covers planner entry, installation binding, and machine facts. All-target Clippy passed for six crates and all three physical publication tests passed on Windows. |
| Root and private target bodies | Native program planning lowers the root and follows its callback and interrupt permissions to find reachable private functions, taking one accepted program, its resolved providers, and installation, and returning the root plus all reachable functions. Object emission takes those bodies, checked entry, runtime provisions, and counters—no longer accepting the native lowering request or earlier verified artifact. Previously the driver copied callback permissions separately before lowering. The contract inventory covers request, returned bodies, and private entry contracts. All-target Clippy passed for nine crates, all three physical publication tests passed (including target replay and linked callbacks), and the Windows CLI test reopened the saved process-ID program with its pinned lock in 35.37 s. |
| Private callable demand | Native program planning reads callback occurrences directly from the checked proposal; each reached function must match its placement, ID, and registrar op in the body's accepted callbacks or interrupts. A dense placement index keeps proposal order among siblings and schedules each body once. Provider setup and the driver no longer build a separate thunk list. The Windows fixture linked its callback, scheduled repeats once, and rejected a missing placement or substituted registrar (explicit full-module input keeps the registrar even when the callback is the entry). The pruned-vs-reached unsupported body experiment stays open. Four physical publication tests, Clippy for four crates, formatting, and contract inventory passed. Stock CLI ran the record callback loop in both engines in 26.07 s, and the standalone consumer reproduced all four saved scalar images byte for byte (PE exited 0). |
| Function placement and object publication | The encoder binds program, target, entry, allocation roots, callback/interrupt permissions, call/stack facts, and frame to the emitted body. Placement reads the optimized layout and carries encoded context and frame into placed text; object construction requires that text with its matching publication. Explicit checks re-verify physical contracts against placement. A Windows regression accepted the scalar program's placement and rejected one from a boundary-call program. Four physical publication tests, Clippy for five crates, formatting, and contract inventory passed; Windows CLI reopened the process-ID program with its host lock in 67.88 s. The dependency checker still sees paths to abstract ops, target ops, and Terminal codec via native verification. |
| Object emission and retained machine facts | The object keeps one publication for its semantic program, frame readback, handler permissions, contracts, stats, and stack plan, and shares immutable call records with the image. Entry checks read the selected machine, target, and execution scope from the input check that produced them. Explicit replay still uses separately retained instructions. |
| Standard library review on Windows | The `posix_errno` refusal reproduces in a three-declaration program reading a provider-owned integer: the checker rebuilt result and input lifetimes from the boundary contract, then asked for a caller storage address for that provider-owned referent. Routing that read through the permission for that provider call fixed it; all 14 returned-reference checks passed on Windows (including immediate read and rejecting a write while the input stays borrowed). Full stdlib check then took 1,609.95 s and failed with 62 diagnostics (filesystem handles, path/array bounds, indexed clauses, invalid refs), producing no host lock. A two-machine file reproduced the bounds bug without importing stdlib: for an 8184-element array, the checker refused both safe `start + position` (`position < count`) and one-past-end (`position <= count`) given `count <= 8184 - start`. Translating the strict bound across exact addition (using integer discreteness, addition, and transitivity) made the CLI accept the safe program and refuse the inclusive one with the original diagnostic. The full library count is from the earlier run. |
| Independent Windows Console host | One reviewed app supplied 63 Windows bindings, two package permission rows, and three accepted roles, but the saved Console program refused write and set-mode because worktree stdlib had local-package ID `7d6cb712` while the saved file required `941293ee` from the original temp directory (both digests come from package name, source context, and canonical directory). The host must independently accept the owning package. A second app reviewed the matching stdlib and supplied 63 bindings, two permission rows, and two roles (fixture host record SHA-256 `97610e3690ad099e59b7f7499a89f47ecd9775100e73fe1588b2c0a8fbf10c4e`). Without producer directory, source, or library path, receivers at `aa48a429e18e` and `31ce285e0e76` compiled the 2,447,506-byte Console file into identical PEs (SHA-256 `6c9836fef56dea0841dc8fbf9ac4e99f764bf48cd72629f43c77d8771c4d6743`). At `31ce285e0e76`, both Psi and PE exited 0, wrote `K\n` (bytes 75, 10), and had empty stderr. Missing host installation, worktree stdlib, or wrong pin all refused before writing output. Stock CLI still needs a passing stdlib review to write its app lock. |
| POSIX metadata buffers in Windows package review | The review flagged `linux_arm64_posix_decode_metadata`, where stdlib took `&filesystem.stat_buf[0]` to view a full stat record (nine such casts across Linux ARM64, Linux x86-64, and macOS ARM64). A standalone program with Linux ARM64 layout and `PosixFilesystem` reproduced the refusal, matching the checker test that blocks enlarging a 1-byte field loan. Lending the aligned 144-byte stat buffer (128-byte ABI record + 16 unused bytes) found offset 0 and alignment 8, then failed on enclosing record layout with `MissingCarrierLayout` because a sibling is an enum. Reference-view checking now reads pointer, descriptor, and case-tag layouts from each retained target layout. All four layout-geometry tests passed (accepting a buffer after an 8-byte enum tag and refusing when another target places it at offset 4). Clippy passed for terminal-semantics (with an existing storage-access warning). The three-layout run passed the ARM64 refusal, then exited 200 in 972.6 s on a leftover second file (words.omg bytes 1929–1930, cast in read). Rerun main.omg alone for native/Psi behavior; package review is separate. |
| Windows native image provider evidence | Native artifact construction now freezes provider IDs, grants, bindings, and native execution reports from one provider input check before accepting the object. Image output verifies artifact, entry, target, and provider selection on the object. The Windows callback fixture rejected a substituted provider selection and still built its normal image. Clippy passed for provider admission, native artifact, and native compiler, along with all three physical publication tests and the CLI saved process-ID test. |
| Native-only scalar comparison | Standalone consumers built on Windows at `aa48a429e18e` and `31ce285e0e76` reopened the saved scalar file and reproduced all four images byte for byte. The Windows PE exited 0 with empty stdout/stderr; the other three images were compared on Windows. |
| Branch layout on Windows | Branch relaxation now hands placement the final layout plus its trace (constructible only by relaxation). The driver forwards it intact, and both current-layout and original-input checks read that trace. All 23 relaxation tests, Clippy for four crates, and the pipeline contract check passed. A follow-up placement edit sends optional originals straight to the object auditor. |
| Entry placement and object audit on Windows | Entry bridges, callable entries, private entries, and hosted/physical program entries carry their producer type through placement and object construction, and image output takes the physical planner's producer type. The fixed-frame auditor compares retained original machine code against the final layout and independently recomputes callee-save needs. Ordinary placement now takes only layout and a counter. All four physical-publication tests, three foreign-adapter compile-fail tests, Clippy, format, and contract ledger passed. The architecture checker reports one violation: image emitter depending on entry planning. |
| Foreign adapter object on Windows | Image emission previously took a planner bridge, locator, application hash, and separate encoded import program. Physical planning now selects the import body for that locator and binds it to bridge and application; encoding, placement, and object construction each output the whole adapter, and the driver forwards them. The Windows loader fixture built the provider DLL, emitted adapter DLLs, and called the real C provider in 7.17 s with `CC=C:/SoftwareDevelopmentKits/LLVM/bin/clang.exe`. Three compile-fail clients caught wrong producer, bridge missing import program, and dismantled object replacing import bytes. Clippy (10 crates), formatting, and contract inventory passed. Image emission still names entry planner's producer type. |
| Adapter symbols and relocations on Windows | Object construction now outputs text section, export hash/name, normalized import symbol, and call-field relocation; image emission consumes them through the normal object linker. The Windows loader fixture produced identical SHA-256 digests on parent `23819eb6513b` and candidate for all four DLLs (acquire, register, complete, release): `13600a02c5072eadb9024d3aa626d1a5cdaa6bb68f4e4aff9f83a69e2ce39817`, `fbb7cbe910af3d94c3b75d489f29231ba24feae751bc7740adb775cd05f5d357`, `9dc0a654df6e84877407aef81fe97b7bc90c0ad3bcae0e22b7b266c180d41185`, `4844b3fafc6bd3fbde6902e27a41ed706a0f5a2468b900a9c0c1a7343e29d674`. The DLLs loaded and called the C provider. Three compile-fail clients rejected wrong producer, bare bridge, and substituted imports. Clippy passed for object-file, image, image-emission, native-compiler, and image-fixtures. The boundary check still flags image-emission's single dependency on entry-planning. |
| Native execution scope on Windows | Scope selection previously picked callback bodies via reached registrar ops while copying all proposed registrations into output. It now marks matching proposals and emits only reached registrations in order, along with exact boundary application requirements. Provider resolution reads those requirements and checks artifact ID; independent validation still recomputes them from the original module, and whole-module scalar setup reads module and storage layouts directly. On Windows, the same artifact kept callback body, registrar, and requirement when entered through the registrar, and dropped all three via its other entry. Three execution-scope tests, native driver build, and Clippy (five crates) passed. Emitting or rejecting a reached unsupported body remains open. |
| Windows path prefix | Stock Windows filesystem drops the named path domain before slicing a prefix; a tiny program reproduced both package errors in 6.9 s. Lowering forwards the shared byte descriptor into a new cast block where the checker lost byte facts. Following the incoming jump keeps the NUL-free predicate while still refusing a split UTF-8 char. Focused tests passed in 0.02 s (91 s build) and 0.03 s (97 s build), Clippy passed for terminal-semantics and checker (existing storage-access warning), and the rebuilt CLI accepted the NUL-free prefix in 10.47 s while refusing an unqualified path with NUL at main.omg:7:20 in 6.41 s. Combined stdlib review remains open. |
| Windows edit loop | With pinned `mbx 1.29.2-omega.1`, two no-change `mbx check --locked -p native-compiler --lib` runs took 59.13 s and 55.53 s because Git's multi-pack index covered only 3 packs. Running `git multi-pack-index write --no-bitmap` (12.78 s) indexed 36,594 packs and cut the next two identical checks to 4.70 s and 4.91 s (same committed Cargo.lock SHA-256). The physical-publication mismatch test then ran in 4.95 s including mbx startup. The full allocation-handoff harness took 608.60 s on the earlier replay edit. |
| Image and runtime handoff on Windows | The process-ID fixture built identical Windows executables from source and from saved Psi after deleting the producer project (exit 0). The receiver rejected a missing binding and a wrong-service binding. Psi interpretation accepted the saved program with its entry signature and Windows target (57.15 s). Runtime entry records both authored providers and full execution selection (including direct host calls). The root object carries runtime forward to image, and publication consumes the finished image. Five compile-fail tests and Clippy (eight packages) passed. |
| Next action | Remove physical-stage dependencies on earlier compiler forms and test substituting a runtime from another program. The zero-decode source fixture now declares its checked provider as a named implementation and its body as a static machine; stage 05 refuses its write at index 8 because array lowering cannot use a provider-computed extent there (keep original array bound and exit 70). Stock saved-file Console, a full installed fatal-handler image, and integrated Windows reference comparison stay open. |
| Open questions | Resolution/typing, target lowering, transitive callable closure, and handler binding still need experiments. Scalar direct and fresh-process routes passed on Windows, and the independent Windows host ran provider-dependent Console in both engines; stock CLI Console and matching-host matrix stay open. [Dependency explanations](#why-the-pipeline-reaches-back) |

At the earlier physical-stage checkpoint, Windows had 18 numbered native stages and 176 workspace packages; `native-program`, `physical-planning`, and `runtime-provisions` were removed. Stages 05–10 keep the selected body's semantic facts, private refs, and installation permissions on the normal path. The native CLI built, Clippy passed for nine physical-stage and driver packages, five compile-fail clients failed as expected, four physical-publication tests passed, and the boundary checker's 17 unit tests passed. The workspace boundary audit still flags stage-bypassing dependencies, and a broader all-target check hit a discarded mbx build-script result during concurrent checkout edits. Independent image/output comparisons remain open.

On the earlier Windows CLI at `243f79c3b216`, the isolated three-record POSIX metadata fixture exited 200 in 935 s: the compiler refused source selection question 429 because the package's `PosixFilesystem` build-time call selected the toolchain declaration across the closed-contract boundary. This records a separate source/build refusal on that revision.

### Integration with main

The Windows migration through `584f2573669` merged onto `94c1d7a0efb`, keeping the separate V2 workspace, current borrow syntax, and main's newer proof and package-review code. The Windows results above were recorded on the migration checkout before that merge.

The active-case visitor added on main asks the lowering type reader which sum cases are proved empty, crossing from Psi stage 04 to stage 05. Move that proof input into the typed trees so specialization reads it there. The native stage-isolation violations and the computed array-extent fixture also remain open.

### Local agent handoff

**Prove the goal on one machine before testing others.** Use the Windows workstation for edits, builds, debugging, and end-to-end checks, keeping one worktree and build directory warm. Record the commit and results once the integrated candidate passes acceptance on Windows, then run that commit on the other hosted targets to catch platform-specific bugs. Fix and verify each bug on Windows before retrying the affected host.

**Organize the compiler first.** Move complete stages and their callers together using the representation map, compiling the affected crates and driver after each batch. Run runtime tests and executable comparisons once the architecture settles on Windows, then triage other hosts.

Start from an existing Omega clone and create this worktree once, reusing it across edits. The branch includes the verified compiler commit and this file.

```bash
git fetch origin refs/heads/slice/native-entry-custody
git worktree add -b work/representation-pipeline ../omega-pipeline-local FETCH_HEAD
cd ../omega-pipeline-local
git merge-base --is-ancestor 8c8a6933f62bd6b5c5c9a0377e53130edd67f48a HEAD
```

1. Read the current-work table, the [entry comparison](#review-record-for-the-linux-entry), and the [verification laws](#verification-laws-learned-from-the-entry-slice) (those hashes are the reusable Linux baseline). Use the qualified mbx version in `tools/mbx-version`; see [repository commands](AGENTS.md#commands) for first-time setup.
2. For a local smoke check, run `mbx test --locked -p omega --test native_entry_custody`. Reuse the recorded Linux results during development and compare Linux executable bytes on Linux during platform triage.
3. Follow the current-work table. The boundary checker flags image emission depending directly on entry planning (`PhysicalRecipeOrigin` ensures only planner-produced entries are accepted). Inspect this contract and the three foreign-adapter refusal tests in `image-emission/src/entries.rs` before editing it.
4. Before switching tasks, update the current-work table and the relevant checklist row with the commit, observed result, remaining work, next command, and any new reach-backs.

### Check an architectural change on the warm Windows build

Pick a focused command from [tests by layer](#focused-tests-by-layer).

| When | Check | Evidence it supplies |
| --- | --- | --- |
| While moving code | Move the producer, data type, and readers together. Compile the consumer with `mbx check --locked -p native-compiler --lib` (or the relevant consumer for other boundaries). | Catches broken types and callers while code is moving. |
| When ownership settles | Run the boundary check and all-target Clippy for the affected crates once, then run the named test covering the contract. Run behavioral tests earlier if they could change the design. | Confirms dependencies, callers, and required refusals. |
| When ready for review | Match the pinned parent's target, inputs, and flags. Compare outcomes and calling plans, emit the scalar binary once, compare bytes, and run it. | Catches behavior changes that compile or dependency checks miss. |
| When scope expands | Run affected package, codec, and permission checks on the workstation. | Covers newly touched behavior. |
| After passing on the workstation | Run the recorded commit on the remaining hosted targets. | Checks the same candidate against each platform's baseline. |

Keep one Windows worktree, target directory, and profile warm, running one build at a time. You can continue reading or updating docs while a settled batch's test runs, attributing results to the commit it built. Use `mbx test --locked -p omega --test native_entry_custody` for entry declarations and `mbx test --locked -p native-compiler --lib physical_publication_tests::object_publication_rejects_placed_code_from_a_different_program -- --exact` for rejecting another body's original inputs. Compare full plans and binaries at review, run Console when Console or package resolution changes, and record build time separately from test time.

If a no-change check slows down, compare wall time against Cargo time. Here `mbx` queried Git for older lockfiles; if Git is the bottleneck, check whether its multi-pack index covers all packs and time before and after refreshing it. The compiler build script fingerprints the source tree (3,787 watched paths on Windows), so editing files during all-target Clippy causes mbx to discard example and test results—wait for Clippy to finish before starting the next edit.

On Windows, the pinned mbx adapter skips shared-cache storage for rebuilt crates (including terminal-semantics, terminal-wire, and terminal-codec) because its checksum guard needs a file change token and non-Unix `change_token` returns `None`. Cargo still reuses outputs in the warm target directory, so keep that directory across the migration. Any future Windows cache fix must prove a same-size edit with a restored mtime cannot reuse stale output.

For stdlib review, group diagnostics by root cause and shrink each uncertain cause into a minimal reproducer (the Windows path prefix reproduced both stock errors in 6.9 s). Compile each stage move through its consumer, run the focused reproducer when the contract settles, rebuild the CLI once per batch of checker fixes, and run full package review once the combined fixes can produce the host lock.

For the Windows array-bounds fix, run `mbx test --locked -p terminal-psi-to-checked-terminal-psi --lib remaining_capacity`. Once the checker accepts the safe case and rejects one-past-end, rebuild the CLI once and run `omega --check main.omg` in each reproducer directory. The first repaired CLI built in 41.28 s (checks took 10.54 s and 7.07 s); final source rebuilt in 42.75 s (9.96 s and 6.06 s) with both tests and Clippy passing. Full library review previously took 1,609.95 s; run it to confirm combined fixes and write the host lock.

**Reuse the parent.** Record Git revision, fixture and library tree IDs, host/target, Rust and mbx versions, features, build flags, inputs, exit codes, and result hashes. Reuse matching baselines across candidates, refreshing only when an input changes or a run proves nondeterministic. A cached compile alone proves nothing about runtime behavior.

### Return to the plan after each work unit

1. **Before starting**, review the A → B → C rule, current entry, checklist row, and acceptance test. Record the active row and commit, and pick an observable outcome that decides the question.
2. **After finishing**, update that row with what happened, the commit, test/inventory command, and result link. Check the box only when its required evidence exists; for partial work, note the last passing check, first failure or missing fact, and exact next command.
3. **Log discoveries before switching tasks.** Attach new callers, side inputs, or counterexamples to the affected row (or add a row). If stage ownership changes, update the stage table, diagram, and experiment record together while preserving the superseded evidence.
4. **Set and reread the next action.** Update the table above with the last verified result and one concrete next step. At phase boundaries, check affected rows against the [work order](#work-order) and [acceptance criteria](#acceptance). At final handoff, reconcile every open row, exception, and pending host run so a fresh agent can resume from this file alone.

**One shared board.** A solo agent updates the table and checklist directly. With multiple agents, the coordinator owns the board and assigns non-overlapping deliverables below; workers return commit, evidence, blockers, and next actions, and the coordinator updates only the checklist parts covered by that evidence.

| Active checklist row or subtask | Agent | Files or investigation scope | Evidence or next action |
| --- | --- | --- | --- |
| Native entry declaration custody | Codex | Psi portable publication → Omega executable entry preparation | Verified on Linux. Scalar ELF, full plans, and refusal matched parent. |
| Provider calling policy requester | Codex, worker-21 | Psi source selections → portable publication → Omega provider execution | Traced both production entry points and selected the Windows raw Console write fixture. |

## Why change the compiler #4030 just merged

PR #4030 removed several backward dependencies, kept streaming, and produced tested binaries, but introduced two problems this plan reverses. [Merge][merge]

1. **It put all seven Psi stages inside one crate.** `01_source-compilation` bundles lexing, parsing, resolution, typing, preparation, lowering, and checking under [`src/operations/`][source-ops]; only lexing, parsing, and `source-syntax` have their own `Cargo.toml`. Readers cannot see stage order from the folder layout, and Rust cannot stop one operation from reading another's private state.
2. **It left program facts travelling beside the native stages.** The driver still passes a proposal, artifact, optimization flags, permissions, and imports separately into planning. [Caller][native-caller] The [side-input table](#close-the-side-inputs) lists nine such cases.

The old folder names were inaccurate too, so we cannot simply restore them. In the old native driver, allocation and post-allocation planning ran in their numbered stages, then the driver called `machine_emission::stage_function_frame` before stage 07 encoded—hiding a real stage. [Historical frame construction][old-frame] This plan keeps an old name only when the receiving code runs on that exact input.

**This reverses a recorded recommendation.** [Question Q-C](https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/atlas/questions.md) recommended one source stage owning Psi 00–06 because resolution and typing alternate and a coordinator wrapped around the old stage calls "is not the replacement". #4030 implemented that. Separate resolution and typing earn separate numbers only if their public handoff is forward-only; see [resolver and typer loop](#the-resolver-and-typer-loop) for the fallback.

## Migration decisions

- **Owner direction.** Keep Psi and Omega independently browsable, preserve streamed first stages, give every public stage one input and one output type, and ship one integrated migration. Ordinary builds pass Published Psi in memory; saving a file is optional. Exact crate splits and shared-type placement still need evidence.
- **Landing.** Ship the direct Published Psi handoff, optional file loader, both stage trees, callers, checks, and docs in one PR. The first source-free build is an internal checkpoint. Pin the pre-migration parent before editing. Steps 0–2 run first inside the PR to fix both stage lists before moving any directory.
- **Stage ownership.** Proposed default: one crate per public stage, one counter per pipeline, and a stated invariant for each same-form pass. Lexing and parsing keep per-file streaming.
- **Resolution and typing.** Test the forward handoff on real deferred bodies. If it changes charged work, activation, or diagnostics, merge same-revision iteration into one public stage, `syntax-trees-to-typed-trees`, shifting later Psi numbers by one. Generated bytes still start a new source revision.
- **Scope.** The Omega-written compiler in `source/subsystems/compiler/source_to_psi/pipeline/` has different final forms; document the difference in the architecture map. This work targets the Rust compiler. [Omega-written Psi][self-psi]
- **Atlas decisions.** Keep Q-C open until deferred-body tests decide its owner, Q-F open until callable closure and late binding are proved, and Q-G open until a named Omega stage joins target bindings to checked candidates, produces ABI plans, and closes provider demand. Link each answer to its caller and a falsifying test. [Earlier questions](https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/atlas/questions.md)

## Why the pipeline reaches back

For each suspect edge, ask **“When could the producing stage first know this fact?”** If it knew the fact before returning, carry it in the output. If it only becomes knowable later, identify the event that reveals it—then defer the choice, reorder the work, or put both steps under one public stage. The table describes the pinned code; repairs and tests remain open.

| Question | Why the current compiler does it | Decision and evidence needed to close it |
| --- | --- | --- |
| Does parsing send an AST back to the lexer? | Each worker lexes one file and parses its tokens immediately. Generated **new bytes** can start another source revision. The observed **same-revision** loop is resolution and typing of deferred bodies. [Streamed caller][stream] · [Generated-source handoff][generated-selection] | Keep per-file token reuse and error order. Test generated-source extension separately from deferred-body activation, recording which revision, selections, and work budget each continuation owns. |
| Why does typing call the resolver again? | Resolution keeps pending bodies because typed symbols, domains, and service reach supply allocation facts needed to finish them. The driver asks the resolver to finish selected bodies, types them, and repeats. Activating everything eagerly could trigger an unused invalid body or blow the work budget. [Allocation preparation][typed-feedback] · [Actual loop][feedback] | Compare parent and candidate on the same unused invalid body, then activate it. Record activation order, diagnostic, and work at the budget limit. Keep separate stages only if a forward handoff matches; otherwise merge the loop under one public stage. |
| Why can Omega still ask Psi about a call? | Checked source owns frozen typed trees. Omega publication reads source selections for entry ownership, and provider setup reads those selections plus package ownership for permissions. A weak pointer checks producer ID; actual reads show which facts need new owners. [Checked owner][checked-owner] · [Publication][published] · [Provider and permission reads][provider-reads] | Use a provider-dependent program. Drop the typed owner **before publication**, then drop the frontend and Build session before Omega entry. Record missing facts. Source choices and IDs belong in Published Psi; target bindings and host permissions enter with the invocation. Classify package permissions by producer and subject, and repeat via saved file with host approval withheld. |
| Why can planning a body reveal another provider or callback? | Picking a provider can expose requirements in its body, and planning the root and callbacks finds surviving private refs transitively. Optimization can erase executable work while portable Psi still requires pre-optimization semantic checks. [Provider closure and policy inputs][closure-question] · [Private-reference walk][callback-walk] · [Portable semantic history][semantic-history] | Pick a provider that adds another requirement. Prune an unsupported callback, then make it reachable. Compare three parent results independently: checked proof requirements, chosen providers/ABIs, and emitted bodies. Record the last pass changing each set; if owners differ, name both handoffs before fixing numbers. |
| Why does instruction selection need a frame measurement? | The installer emits a stack guard for **another body** (the handler), using that handler's measured stack size. Guard constants can affect later instruction rewrites, so moving the number later could change the measured code. [Selection read][guard-requirement] · [Stack check][guard-stack-check] · [Constant rewrite][guard-opt] | Test reachable handler/installer pairs near stack and encoding thresholds. Record selected instructions, frame sizes, charged work, and final bytes. Keep late binding if these stay stable; otherwise bind where they stabilize or merge the coupled stages. |
| Why do objects, images and products still take earlier inputs? | The driver attaches imports after building the object, image checks take earlier artifacts separately to map proof requirements to byte ranges, and Build attaches runtime provisions after the native artifact finishes. [Object construction][object-side] · [Image inputs][late-psi] · [Late provisions][late-provisions] | Let object construction own its imports and refs. Carry checkable proof requirements to final byte ranges while keeping independent checks. Return a complete requested product. Swap an import, occurrence, byte range, or runtime provision and confirm the right receiver rejects it. See [side-input tests](#close-the-side-inputs). |

### How to recognize a recurring boundary problem

Trace **one fact at a time**: record the fact and subject, when it first becomes knowable, where it is created, who reads it first, and how that reader gets it. Count distinct producers and handoffs. Multiple CLI commands hitting the same helper test route coverage, not separate handoffs.

| Observation in the trace | Hypothesis | Test that distinguishes it |
| --- | --- | --- |
| The predecessor already owns the fact, but a later stage asks the driver for it. | The predecessor's output is incomplete. | Put only the owned fact into the output, remove access to the driver's copy, and compare behavior, permissions, and work with the parent. |
| The reader receives an earlier compiler owner just to answer one narrow question. | The boundary exposes more state than needed. | Extract the needed fact with its subject ID, drop the earlier owner, and test both valid and substituted subjects. |
| A later choice creates work for an earlier step on the same subject. | The split hides a real feedback loop. | Test dormant vs. active variants. Try a forward handoff and compare activation, diagnostics, and work; if it fails, log the counterexample and test one combined stage. |
| The apparent loop refers to a different subject or revision. | Cross-body scheduling or newly added input. | Record both IDs. For handlers, test late binding at real frame thresholds; for generated source, trace its fresh revision and work budget. |

For each pattern, write what it predicts on a second independent handoff and where it should fail. Carrying a known import completes an object, whereas a handler stack size only exists after measurement and needs a different argument. Record outcome, commit, and fixture beside the hypothesis. One counterexample disproves a universal split; repetition alone never justifies a shared crate or extra stage.

## Names and directory ownership

Keep the pipeline linear: each numbered stage reads the previous form and outputs the next. Use `X-to-X` for same-form passes and `X-to-Y` for conversions. Reuse existing stage crates and the native driver; do not add new crates for migration work.

After folding crates, trace every value from the stage that establishes it through each intermediate output to its consumer—field reads, helper calls, and driver arguments all count. Each stage must read everything it needs from its declared input. Test the normal compiler entry and verify that a later stage rejects evidence produced for a different body, even with identical output bytes.

**Omega** names both the whole compiler and its target-specific half; write **the Omega pipeline** for the second meaning when both appear. **Psi** names the frontend and its portable format. **Terminal Psi** is the internal form checked before publication. Published Psi holds the checked program and portable evidence; its `.psi` encoding supports saving, inspection, and standalone builds. "Native emission" refers to work inside Omega.

*judgment*. Keep the existing domain paths so opening either `pipeline/` directory shows its stages in order. [Current Psi tree][current-psi] · [Current Omega tree][current-omega]

```text
omega-rust/
  psi/compilation/pipeline/
    00_source-files-to-tokens/
    01_tokens-to-syntax-trees/
    02_syntax-trees-to-symbol-resolved-trees/
    03_symbol-resolved-trees-to-typed-trees/
    04_typed-trees-to-prepared-typed-trees/
    05_typed-trees-to-terminal-psi/
    06_terminal-psi-to-checked-terminal-psi/
    07_checked-terminal-psi-to-published-psi/
  omega/compilation/pipeline/
    01_compilation-request-to-admitted-inputs/
    02_provider-demand-to-selected-execution/
    03_terminal-psi-to-abstract-operations/
    04_abstract-operations-to-abstract-operations/
    05_abstract-operations-to-target-operations/
    06_target-operations-to-selected-instructions/
    07_selected-instructions-to-selected-instructions/
    08_selected-instructions-to-register-homes/
    09_register-homes-to-post-allocation-machine/
    10_post-allocation-machine-to-framed-machine/
    11_framed-machine-to-bound-framed-machine/
    12_bound-framed-machine-to-selected-form-encoding/
    13_selected-form-encoding-to-resolved-layout/
    14_resolved-layout-to-resolved-layout/
    15_resolved-layout-to-placed-functions/
    16_placed-functions-to-objects/
    17_objects-to-image/
    18_finished-products-to-installed-files/
```

**Name each stage after the Rust type it returns.** Because Psi is target-neutral, a form carrying target bindings and ABI plans is not called Psi—"target-bound program" is a placeholder until step 2 names the real type. On the Psi side, today's checked type is `AcceptedTerminalSource`; confirm `checked-terminal-psi` and `published-psi` against what stages `06` and `07` actually return.

Three placements need answers in [step 1](#work-order):

- **Today's `00_compilation-inputs`.** It checks target names, product options, rollback requests, and installation assumptions "before an individual target starts source or native planning". [Stage 00 today][inputs-stage] It runs before Psi yet lives under `omega/`, and Psi's `01` shares a counter with Omega's `00`, `02`–`10`. With two counters, assign each request to Psi or Omega and place its code accordingly; Psi may not import from `omega/`.
- **The drivers.** The top-level driver connects both public entry points, the Psi driver streams files, and the Omega driver runs one target-scoped build. Name each crate and define what `compiler/`, `native-compiler/`, and `products/` retain.
- **Omega's first stage name.** The first two candidate names split host input checks from target lowering. Finalize the split against their input types, invariants, and callers.

Each stage exposes one transformation, its input/output types, and a benchmark. Benchmark the real streamed lex-then-parse pair alongside individual stages so timings reflect buffer reuse.

## The whole route

Both routes below enter Omega at the same point.

```mermaid
flowchart LR
S[Source files] -->|compile and seal| P[Published Psi]
P -->|pass in memory on an ordinary build| A[Omega admission for one target]
P -->|optionally encode and save| F[.psi file]
F -->|load and validate in a later process| A
A -->|realize and emit| B[Binary]
```

The maps below summarize the proposed ordinary build; some arrows group adjacent stages for readability, while stage tables and APIs define exact handoffs. Arrows labeled *prove* mark boundaries step 2 must settle.

Psi, one file per worker until syntax pages finish:

```mermaid
flowchart LR
F[Admitted source file] -->|lex one file| T[Tokens]
T -->|parse, then reuse the token buffer| S[Syntax pages]
S -->|resolve, then type · prove the split or merge them| R[Typed trees]
R -->|prepare and evaluate| P[Prepared typed trees]
P -->|lower| L[Terminal Psi]
L -->|check the unoptimized program| K[Checked Terminal Psi]
K -->|seal checked program and evidence| PUB[Published Psi]
```

Omega, for one target build:

```mermaid
flowchart LR
PUB[Published Psi] -->|admit the program, its producer and the target invocation| A[Admitted Psi]
A -->|bind providers and ABI plans · prove the owner| B[Target-bound program]
B -->|lower, then optimize| O[Abstract operations]
O -->|lower all demanded bodies · prove where demand closes| D[Target operations]
D -->|select, optimize, assign register homes| I[Register homes]
I -->|plan frames and measure bodies| M[Measured physical program]
M -->|bind installers to measured handlers · prove stability| G[Bound physical program]
G -->|encode bodies, bridges and helpers| E[Encoded program]
E -->|place fixups and relax branches| H[Resolved layout]
H -->|build objects and link the image| J[Binary]
```

These diagrams use only the syntax the atlas builder supports: `flowchart LR`, `id[label]`, and labeled `-->` arrows. Node colors come from `tools/atlas/artifacts/diagrams.json`.

**Reading the two entry points.** Syntax pages accumulate while each worker reuses its token buffer; a Build that adds new source starts a new Psi revision. At Omega's entry, a target invocation provides the published artifact, host permissions, target description, bindings, policy, budgets, and declared binary dependencies; Omega's stages read their successive forms from there. Default Psi builds run no Psi optimization, and a nonempty pass list currently fails before publication. [File loop][stream] · [Publication refusal][opt-refusal] · [Host entry contract][host-admission]

**Follow one call.** When source calls `Console::write`, Psi records the exact requirement application and its checked candidates in the published program. Given that program and a Linux invocation, Omega pairs the matching Build binding with an eligible candidate, approves the calling plan, and lowers the call (for Linux x86-64, syscall 1 belongs to target lowering). A Windows invocation supplies its own binding for the same portable requirement; changing Build source is a different comparison. [Portable product][portable-spec] · [Current demand projection][projection]

The historical [colored pipeline map](https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/atlas/artifacts/pipeline-map/original.html) remains for reference.

### What qualifies as one representation

- The caller passes one current program value. Every input affecting meaning, choices, verdict, or output bytes has a named producer, enters at invocation or the stage that computes it, and stays in later forms until its last reader.
- Each result has one owner and a documented invariant. For a `Y → Y` pass, state what it improves or checks and what input catches a missing pass. Every stage runs from the previous stage's output alone.
- A `Context` holding an earlier syntax tree, Build handle, provider registry, or callback violates this rule even as a single Rust argument, as does any `Arc`, weak pointer, or ID that can open those objects. A representation may carry tables, bodies, and owned source locations describing the current program.
- Workers may use private scratch buffers and stream per file or chunk; tracing observes from outside. If a validator requires extra data, both the request and its data travel in the representation. A validator may reject a result, and only the producing stage may construct the next form.

## Proposed Psi stages

*judgment*. Keep old spellings where handoffs match. Each row gets a Cargo crate, input type, output type, and production caller; links point to current code.

| Proposed Psi directory | What the stage must own | Code to separate |
| --- | --- | --- |
| `00_source-files-to-tokens` | For one accepted file: bytes, source ID, spans, and literal data needed by the parser. | [Lexer][lexer] and [the streamed caller][stream]. |
| `01_tokens-to-syntax-trees` | Parse that file's tokens into a syntax page, then reuse scratch storage. Keep authored spellings and roots. | [Parser][parser] and [exact-byte adoption][adopt]. Package discovery can reuse the parsed page. |
| `02_syntax-trees-to-symbol-resolved-trees` | Scoped declarations, stable authored IDs, lexical uses, and finite candidates for type-dependent uses, keeping unresolved facts at their occurrence. | [Resolver][resolver]. Currently, deferred bodies receive selections and allocation state back from typing. |
| `03_symbol-resolved-trees-to-typed-trees` | Type the resolved program, giving typed selections and generated specializations IDs that never rewrite resolver tables. | [Typing][typing] and [today's loop back into resolution][feedback]. |
| `04_typed-trees-to-prepared-typed-trees` | Run requested preparation and evaluation, recording exact charged work, a frozen typed form, and any refusal. | [Preparation][prep] and [source check entry][source-judge]. |
| `05_typed-trees-to-terminal-psi` | Build the full input to the lowered-form checker—demanded generic bodies, proofs, and installation reach—tied to source locations. | [Structural lowering][lowering] currently takes a separate compilation list and publication mode; [factory][factory] still tweaks conditional reach before checking. |
| `06_terminal-psi-to-checked-terminal-psi` | Run the lowered-form checker on the exact unoptimized module, preserving rejection, incomplete work, and invalid input. | [Checker verdict][judge] · [Accepted source][factory] |
| `07_checked-terminal-psi-to-published-psi` | Package the accepted program, verdict, portable requirements, and declared evidence into self-contained Published Psi. The combined driver passes it in memory to Omega; explicit saves write canonical bytes. Empty pass selection skips optimization and re-checking; nonempty selection keeps its refusal. | [`SourcePublication::publish`][psi-publish] in Psi, plus the portable parts of Omega's `02_portable-publication`. [Manifest][pub-manifest] · [Public product][portable-spec] · [Selection refusal][opt-refusal] |

**Optimization contract.** The planned future route checks the unoptimized module, runs selected Psi passes in canonical order, re-checks the result (a second-check failure is a compiler bug), and publishes evidence for that result. This migration keeps the current refusal on nonempty pass selection, with tests separating it from source errors and from successful empty selection. [Specification][opt-order]

**Streaming is part of the contract.** Workers may overlap files in a batch; on one worker, file A is lexed and parsed before its token buffer serves file B. Preserve three rules: a later lex error outranks an earlier parse error, reused pages check exact bytes and index, and #4053's authored transitions, assembly, and spellings survive. Test a modified file with the same name and a reused page under a different scope. [File loop][stream] · [Reuse controls][reuse-tests] · [Authored assembly][asm-tests]

### The resolver and typer loop

**Typing currently calls back into resolution in two places**, which blocks splitting them cleanly:

- When generated source extends the program, the Psi driver passes authored declaration selections from typing back to the resolver. [Generated-source handoff][generated-selection]
- When activating deferred bodies, the driver loops: typing builds allocation state from typed symbols, domains, and service reach; the resolver completes selected machine bodies; typing checks them; repeat until done. [Allocation handoff][typed-feedback] · [The loop][feedback]

Some guards already exist: `lower_seeded_extension` rejects a continuation paired with a different resolved base (`CrossPairedResolvedBase`) or modified retained roots (`RetainedResolvedRootsChanged`). [Existing refusals][continuation-refusals] Step 1 lists existing refusals before step 2 adds tests.

*judgment*. Test the forward design first: the resolver emits stable IDs and all valid candidates, and the typer completes selection without calling back. New source bytes always start a new revision at Psi's entry. If this changes activated bodies, diagnostics, or charged work, log the exact counterexample and merge same-revision iteration into one public stage. Either way, the resolver only reads named data for its own authenticated program. [Copied tables][resolved-tables]

### Build can supply new source

Record when Build compiles and evaluates, what values and costs return, and which new bytes enter as fresh source. Child compilations use their own source through the normal entry; parent resumption requires exact origin and cost records, including on failure. If a source body can only activate after typing, prove its forward contract on real Build and package fixtures before fixing the boundary—reading unused invalid source eagerly would change language behavior. The package diagnostic path that rescans bundled build files also needs a named producer for its spelling table. [Build continuation][build-resume] · [Import discovery][discovery]

## What Psi publishes and what Omega supplies

*judgment*. Define the published artifact and its independent reader first. Psi publishes the executable program, IDs, declared external requirements, calling declarations, and self-checkable evidence, including any body choice already fixed by source semantics. Omega binds open requirements and decides how each reached call lowers on the target (concrete ABI, instruction, or syscall number). Document the version, decode limits, ID rules, and compatibility rules. Source debug info stays optional and inert—readers cannot use it to restart the source compiler.

| Owner | Can provide | Proof of the boundary |
| --- | --- | --- |
| Psi publisher | A frozen portable program with its ID, declared requirements, and evidence. | Drop the typed-source owner before publication. Run the in-memory handoff, then separately save and load the value and verify its canonical ID. |
| Native invocation | Host approval for the exact artifact digest and producer, one target, its description, bindings, policy, budgets, and permitted imports. | Freeze a target-scoped first input. Different targets can select different providers from identical portable bytes; native stages never query live Build state. |
| Omega compiler | A binary compiled from the portable program for that invocation. | Link a native-only consumer against the published Psi format and run it without source compiler crates or source files. |
| Shared definitions | Only definitions named producers and consumers truly share (portable wire schema, stable IDs, bounded codec). | Document who writes and reads each definition, why side-local definitions cannot suffice, and the limits of any executable methods. |

**The in-memory handoff.** The combined driver passes Omega the frozen value and invocation inputs directly, with no temporary Psi file or encode/decode round trip. Explicit saves call the writer; file consumers run bounded decoding and structural checks to recover the same program ID, then enter the same Omega pipeline. Both paths tie approval to the exact program and producer; the file carries no host permission of its own. [Portable product][portable-spec] · [Separate consumption][host-admission]

**Receiving-host permission.** Inspection runs bounded decoding and structural checks. Native builds also require host approval for that artifact and producer—checked once at target entry and carried forward. A digest copied from the file cannot grant host permission. Apply the same check across standalone, combined, and embedding entry points. [Separate consumption][host-admission]

**The format crates already exist.** `terminal-psi`, `terminal-psi/wire`, and `terminal-psi/codec` live under `psi/compilation/representations/` with no dependency on the source compiler. [Codec manifest][codec-manifest] Step 3 first checks whether they already form the "smallest Psi format crate both sides can use" and lists anything missing before creating any new crate.

**Publication must cross the firewall.** Psi stage `07` cannot import Omega crates, yet today `02_portable-publication` sits under `omega/` and depends on four Omega crates: `target`, `effects` (`native-effects`), `backend-plan` (`provider-plans`), and `package-compilation`. [Manifest][pub-manifest] Psi already owns `SourcePublication::publish`, producing `PortableTerminalProgram`. [Psi publication][psi-publish] Step 1 splits the Omega crate: portable program data moves to Psi `07` or the format crates, while target, provider-plan, and package code stays in Omega. Start with `provider_demand.rs`. [Published provider demand][projection]

**How far the source compiler reaches into Omega today.** Seven Omega crates depend normally on `source-compiler` (`01_source-compilation`): `build-settings`, `compiler`, `02_portable-publication`, `products`, `build-declarations`, `package-compilation`, and `review-evidence`. Two more use it only in tests: `03_native-program-planning` builds fixtures via `source_compiler::lowering::lower_bodies` and `source_compiler::checking::discharge` [Fixture][native-test-fixture], and `image-emission` lists it as a dev-dependency. Compute the native-only consumer's dependency closure to see which edges must move (a combined driver may depend on both compilers). Use prebuilt published fixtures to test the source-free path independently. Reproduce the list from the repo root:

```bash
grep -rl --include=Cargo.toml '01_source-compilation"' omega-rust
```

**The clearest single case.** `PublishedProgram` holds a `Weak` pointer to `PortableTerminalProgram`, its constructor reads source selections for entry ownership, and its crate imports `source-compiler` and `package-compilation`. The weak pointer does not mean runtime re-reads source, but it ties the published type to a source-side Rust ID. Split source-local deduplication from portable data, verify ownership against the frozen artifact ID, and keep all refusals for substituted programs and grants. [Published type and constructor][published] · [Manifest][pub-manifest]

**Target-dependent values need an owner.** When Build picks a different entry or source set, record the new input. When a value depends on a target address model or chosen provider, keep the request in Published Psi and resolve it against the native invocation (and specify how the Psi interpreter binds it). Build currently finishes scalar requests for roots and components; reproduce exact charge, result, and refusal for reached requests, and never fold a target-dependent value into a portable constant. [Build caller][component-scalars] · [Scalar evaluator][scalar-eval] · [Published provider demand][projection]

The CLI can write and inspect `.psi` files today, proving readback for inspection; standalone native compilation from `.psi` is *unverified*. Define one Omega entry for frozen Published Psi: combined builds pass it in memory, and the file loader passes it after validation. If portable bytes omit a needed fact, name its owner and compatibility cost first; any wire-format change needs an explicit decision and old-format tests. [Public inspection test][inspect-test] · [Portable product specification][portable-spec]

**A boundary Rust enforces.** Psi owns its writer and stages; Omega owns its native loader and stages; a combined CLI depends on both. Omega stages must build in Cargo with Psi stage crates physically absent and no source compiler hidden behind features, re-exports, or build scripts.

## Proposed Omega stages

*judgment*. Historical names serve as a starting point to test against real types. A new invariant or program form earns a stage; final names and numbers follow what step 2 proves, including any binding or framing stage.

| Historical Omega directory | What must cross the boundary in the repaired compiler |
| --- | --- |
| New entrance and lowering before historical `00` | Candidate `00_native-invocation-to-admitted-psi` verifies artifact and host approval and freezes target inputs. Candidate `01_admitted-psi-to-target-bound-program` joins reached requirements to checked candidates and bindings, evaluates calling policies, and outputs provider and ABI plans. Prove transitive provider demand and missing/mismatched binding refusal before closing Q-G. |
| Historical `00_terminal-psi-to-abstract-operations` | Takes the target-bound program, reads its frozen choices, and emits abstract ops. Renumber this and all later stages consecutively after proofs; historical numbers below reflect the old tree. |
| `01_abstract-operations-to-abstract-operations` | Optimize abstract ops using accepted choices, proof checks, and budget while preserving semantic ID and naming each pass's invariant. |
| `02_abstract-operations-to-target-operations` | Lower all needed bodies to target ops. Candidate point to close the callable list—prove exact match with post-optimization private refs in the transitive callback experiment so no later pass creates new bodies from portable code. |
| `03_target-operations-to-selected-instructions` | Select instructions for the full callable list, keeping symbolic guard and entry refs whose addresses resolve later. |
| `04_selected-instructions-to-selected-instructions` | Run instruction rewrites while preserving register/effect requirements, source locations, and the full callable list. |
| `05_selected-instructions-to-register-homes` | Assign register homes and spills for the target register model, carrying assignments, frame needs, and machine IDs forward. |
| `06_register-homes-to-post-allocation-machine` | Build executable alternatives and frame recipes; handlers measure stack costs needed later to bind their installers. |
| `07_post-allocation-machine-to-selected-form-encoding` | Encode every framed, bound body, bridge, and entry. Add a separate framed or bound stage if producer and consumer require it (the old driver called the framer outside these stages). [Historical call][old-frame] |
| `08_selected-form-encoding-to-resolved-layout` | Place encoded alternatives and fixups for kept bodies, carrying bytes and patch fields needed by branch relaxation. |
| `09_resolved-layout-to-resolved-layout` | Relax eligible branches, recheck frame-dependent distances, and output resolved offsets and layout evidence. |
| `resolved-layout-to-objects`, then `objects-to-image` (unnumbered until sequence is fixed) | Objects hold sections, symbols, imports, and relocations; image construction places objects into executable bytes; file installation writes finished images and returns a receipt only after a successful write. |

The native driver calls numbered stages directly: stage 10 frames retained bodies, stage 11 binds installations from measured frames, stage 12 encodes bound bodies, and stages 13–18 resolve layout, relax branches, place functions, emit objects, build images, and install files. The dependency audit tracks remaining access to earlier stages. [Current stage map](omega-rust/pipeline.md#connected-program-route)

## Close the side inputs

Classifications and targets below are *judgment*. Each row pairs a current bypass with a test that would disprove the fix.

| Observed on the reviewed revision | Required ownership | Test that would disprove it |
| --- | --- | --- |
| Driver passes native proposal and artifact alongside optimization flags, permissions, imports, scalars, and installation assumptions. [Caller][native-caller] | Accept external choices at entry, carrying exact program, target, origin, and remaining uses so the next stage takes one target-bound program. | Compile the same portable bytes for two targets, swap a binding, address model, or grant across runs, and assert refusal. |
| Instruction selection reads each handler's measured stack size while selecting the installer, forcing handlers to plan before root; later binding takes frame, resources, handler table, and root as four arguments. [Requirement read][guard-requirement] · [Handler order][handler-loop] · [Binding][bind] · [Caller][bind-caller] | Use a symbolic guard with known effects, register rules, and encodings, then bind it from the measured program after all frames are measured (adding a stage only if it establishes a whole-program invariant). | Reject mutated measurement with identical total bytes, swapped placement/root, and demanded cycles. Check shared handlers, unreachable cycles, exact stack threshold, and prove late values never alter instruction selection or frame size. |
| Root can already have a native plan when the driver asks for private callable plans. [Root and callback route][callback-caller] · [Callable lowering][callables] | Carry candidate IDs and call facts; close the *demanded* list at the last pass that can select it, before physical planning, keeping lazy refusal and per-body costs. | An unsupported callback pruned by optimization stays unused; making it reachable refuses. No callback re-enters an earlier producer. |
| Driver keeps imports and private refs beside the object and attaches them later. [Object handoff][object-side] | Encoding owns bytes, layout owns placement, and object construction owns full symbols, imports, and relocations read by image emission. | Drop or swap one import or private ID and require object/image refusal; fail the last object and confirm no image installs. |
| Shared `native-effects` resolves grants against candidate plans and declaration IDs. [Grant resolution][grants] · [Trust caller][trust] | Move selection into its numbered stage; independent checks verify output rows against evidence, and shared records list producers and consumers. | Test duplicate, missing, wrong-package, and wrong-application grants; any shared API that makes fresh selections fails review. |
| Runtime can build an installation from a proposal, and stage 10 calls image code to install a macOS package. [Runtime][runtime] · [Publication][product-write] · [Image installer][image-write] | Compiler and native entry produce the completed installation; runtime binds host resources; only the publishing host writes files and records installation. | Run Psi-only and retained-image paths; change target/manifest or drop native layout and assert refusal. Failed writes or missing paths never return a receipt. |
| Image emission takes Terminal Psi, selected plans, provider evidence, and physical originals separately; evidence derivation reads Terminal Psi for occurrence IDs. [Image entrance][late-psi] · [Evidence derivation][semantic-evidence] | Carry checkable semantic proof requirements through lowering and bind them to object ranges and final image bytes, recording any unresolved checks. | Swap a Terminal occurrence or final linked range while keeping the producer's digest; receiver must catch it in both ordinary and replay modes. |
| Build attaches runtime provisions after receiving the native product. [Caller][late-provisions] · [Product setter][published-add] | Include full runtime installation when producing the requested product; binding transient host resources has its own execution boundary. | A component grant, target, or list from another build cannot patch an already produced product. |
| Explicit validation retains earlier forms for replay. [Retained object][object-side] · [Object verifier][audit] | Accept named validation requests at entry, check transitions while real inputs/outputs exist, and carry ID-bound evidence. Ordinary output exposes no earlier stage. | Validated and ordinary builds emit identical bytes; missing originals, mismatched owners, or mutated facts refuse; verifier-only builds disable producer callbacks. |

```mermaid
flowchart LR
A[Measured physical program] -->|bind each guard to its handler| B[Bound physical program]
B -->|encode the whole roster| C[Encoded program]
```

This handoff only earns a stage if the measured program already ties every reached handler's measurement to its physical body and placement—wrapping four driver references in a tuple keeps the same dependency.

**Symbolic guards are not yet proved possible.** Instruction selection reads the handler's `required_bytes()` in `validate_stacks`, and guard values become machine constants (`aligned` materializes `alignment - 1`). [Stack check][guard-stack-check] · [Alignment mask][guard-materialization] Two later passes treat constants specially: spilling copies `MaterializeI64`, and physical optimization rewrites exact zero to `xor`. [Spill path][spill-materialization] · [Zero rewrite][guard-opt] A placeholder could shift register use, instruction bytes, or budget. Trace real guard constants across these thresholds; the table's byte and refusal tests decide viability.

**Transitive callback experiment.** Pin a program where root keeps callback A, A keeps callback B, and candidate C is unsupported on this target. First let optimization prune C and record retained IDs, edges, per-body work, diagnostics, and output on the parent; in the twin, keep C reachable and record its refusal. The closure stage must match both outcomes and include B without asking earlier stages for new bodies. If a later pass changes edges, move closure to that pass or merge both under one owner. Test this separately from handler-guard binding. [Root and recursive callback walk][callback-walk]

## What can stay shared

For each shared public type or function, list its definition, real writer, production readers, and exact agreed fact—including trait impls, conversions, constructors, re-exports, and methods. Explain why stage ownership plus a narrow public type is insufficient. Default to stage ownership until multiple stages actually read it. [Retired contract inventory at `aa8030676ef2`][ledger]

A good shared candidate is the layout record (machine ID, offset, length): layout writes it, objects carry it, and image emission verifies bytes and relocations independently. Encoding and bounds checks belong on the data type; searching for providers, picking deployments, or synthesizing instructions changes the program and belongs in a numbered stage (even for pure functions). [Layout record][layout-data] · [Producer][layout-writer] · [Image reader][layout-reader]

**`psi/foundation/` needs the same audit.** Ruling 3 limits foundation to primitives, yet it holds eight crates (`arena`, `bignum`, `compiler-storage`, `diagnostics`, `execution-admission`, `graphs`, `source-text`, `wire`) referenced by 63 Omega manifests. Step 1 classifies each as a primitive or as compiler logic belonging to a stage; none has been audited yet.

The Omega-written Psi compiler is outside this migration's scope; its typing stage takes both syntax trees and name resolution. [Omega-written Psi][self-psi] · [Typing caller][self-call]

## Migration checklist

**Start here after a handoff.** The checkboxes below track implementation and verification (currently open); the pinned physical inventory is generated and reconciled. See [causal explanations](#why-the-pipeline-reaches-back) for context, [work order](#work-order) for sequencing, and [acceptance criteria](#acceptance) for targets. Checked boxes must cite evidence on the candidate commit; baseline evidence stays tied to its own commit.

For each box, list the owning crate or boundary, real caller, fixture or inventory command, commit, and result. Leave partial items unchecked with a one-line status and next step. If an experiment merges two stages, keep both rows and point them to their shared owner and counterexample; if an item is removed, record its replacement or removal evidence.

### Establish the coverage baseline

- [ ] **Pin the comparison.** Record parent and candidate commits, toolchain, targets, features, flags, bindings, budgets, and fixture hashes; list parent passes, refusals, and known failures separately.
- [ ] **Enumerate contracts.** The ledger at `aa8030676ef2` lists 52 roots and 1,746 file/item pairs (926 carried records, 488 definitions, 166 producers, 94 checkers, 41 test helpers, 31 host ops). Regenerate counts on the parent and account for every old pair (retained, moved, split, merged, removed) and every new pair. [Pinned ledger][ledger]
- [ ] **Find what the ledger misses.** Independently enumerate workspace manifests, normal/build deps, target/feature configs, public entry points, drivers, and stage constructors. Walk callers from CLI, Build, packages, embedding APIs, and runtime—including re-exports, trait impls, callbacks, and feature-gated paths—and add any unmapped caller as a new row. [Existing boundary checker][boundary-checker]
  - On parent `aa8030676ef2`, `cargo metadata --locked --no-deps --format-version 1` and Atlas `scanlib.Workspace` found 157 packages, 1,523 normal workspace dep declarations, 1 build dep, 170 dev deps, 2 proc macros, and 3 build scripts. `tools/atlas/evidence/scripts/stage_dependencies.py` flagged 36 normal/build edges from outside numbered stages into them; caller tracing still must show which production paths use them.
- [ ] **Map both directions.** Trace forward from each stage's output to every reader and backward from each reader to the origin of every decision-bearing field (when knowable, where carried, last reader, external permissions—including caches, closures, driver tables, and late setters). Moving files alone does not close this box.
- [ ] **Place shared and host code.** Classify drivers, compilation inputs, format crates, foundation crates, and shared types, listing real writers/readers and any methods that alter a program. Track test-only routes separately and note stage-name differences in the Omega-written compiler.

Use one row per item or handoff; one fixture may cover multiple rows if its trace identifies each.

| Parent file/item or new item | Route and actual caller | Producer → input form → reader | Candidate owner and disposition | Positive result and negative control or justified exception | Evidence revision and status |
| --- | --- | --- | --- | --- | --- |
| Starting example: `provider_demand.rs::capture_origins` | Portable publication and provider setup; trace all parent callers | Source selections, package ownership, and invocation bindings → provider origins | Proposed split between Published Psi and Omega entry; trace each permission's producer | Provider-dependent program after dropping source owner; withhold or cross-pair permission | Open · [parent reads][provider-reads] |

At Windows checkpoint `31ce285e0e76`, the ledger has 64 roots and 2,032 file/item pairs vs. 52 roots and 1,746 pairs on parent `aa8030676ef2`. Of 1,225 pairs at the same path and name, 57 changed Rust signature. The raw diff has 521 parent-only and 807 candidate-only pairs; Git rename detection (50% similarity) matches 395 by name across renamed files (364 identical signatures, 31 changed), leaving 126 parent-only and 412 candidate-only pairs. Another 29 share a unique name, kind, and signature across split files and need producer/reader review. Before those 29 matches, the largest unpaired parent groups are portable publication (41), native compiler driver (20), product entry (18), and physical program facts (15).

### Physical line inventory at the reviewed revision

This file inventory reproduces directly from Git; all 40,692 path/object pairs matched an independent tree listing. Run the script below from the repo root (passing the candidate commit to inspect a candidate) to print one TSV row per tracked path and totals on stderr; track decisions and status in this file's tables.

```bash
python3 - aa8030676ef29dd7506dbb2111e4f1ae57e81004 <<'PYTHON'
import csv
import json
import subprocess
import sys
from collections import Counter
from pathlib import PurePosixPath

revision = sys.argv[1]
tree = subprocess.check_output(["git", "ls-tree", "-rz", "--full-tree", revision])
entries = []
for entry in tree.split(b"\0"):
    if entry:
        header, name = entry.split(b"\t", 1)
        mode, kind, object_id = header.decode().split()
        entries.append((name.decode(), mode, kind, object_id))

ledger = json.loads(subprocess.check_output(
    ["git", "show", revision + ":omega-rust/pipeline-contracts.json"]))
items = Counter(row["file"] for row in ledger["items"])
manifests = {PurePosixPath(name).parent for name, *_ in entries
             if name.endswith("/Cargo.toml")}
writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
writer.writerow(["path", "git_object", "kind", "physical_lines",
                 "line_range", "nearest_manifest", "ledger_items"])
totals = Counter()
cache = {}
with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                      stdout=subprocess.PIPE) as reader:
    for name, mode, kind, object_id in entries:
        totals["entries"] += 1
        line_count = None
        label = "gitlink"
        if kind == "blob":
            if object_id not in cache:
                reader.stdin.write((object_id + "\n").encode())
                reader.stdin.flush()
                size = int(reader.stdout.readline().split()[2])
                data = reader.stdout.read(size)
                assert len(data) == size and reader.stdout.read(1) == b"\n"
                try:
                    data.decode("utf-8")
                    is_text = b"\0" not in data
                except UnicodeDecodeError:
                    is_text = False
                cache[object_id] = (data.count(b"\n") + int(bool(data) and
                                    not data.endswith(b"\n"))) if is_text else None
            line_count = cache[object_id]
            label = "text" if line_count is not None else "binary/non-UTF8"
            if mode == "120000":
                label = "symlink"
        totals[label] += 1
        totals["physical lines"] += line_count or 0
        if name.startswith("omega-rust/") and name.endswith(".rs") and label == "text":
            totals["omega-rust Rust files"] += 1
            totals["omega-rust Rust lines"] += line_count
            totals["omega-rust Rust files with ledger items"] += int(name in items)
        manifest = next((str(directory / "Cargo.toml") for directory in PurePosixPath(name).parents
                         if directory in manifests), "")
        writer.writerow([name, object_id, label, line_count,
                         f"1-{line_count}" if line_count else "", manifest, items[name]])
    reader.stdin.close()
    assert reader.wait() == 0
print(dict(totals), file=sys.stderr)
PYTHON
```

The scan counted 40,612 text files (3,048,738 physical lines including comments, blanks, tests, docs, and fixtures), 79 binary/non-UTF-8 files, and the pinned `samples/apps/squalr` submodule (excluding submodule contents, untracked files, and build outputs). Lines use LF endings plus any final unterminated line; shared blobs count once per path.

Under `omega-rust/`, 2,802 Rust files hold 1,681,655 physical lines. Only 61 of those files (13,950 lines) contain items in the contract ledger, which tracks selected definitions rather than full-file coverage. All behavior reviews and memory/file, permission, and linearity experiments remain open.

| Area under `omega-rust/` | Rust files including tests | Physical Rust lines | Files with ledger items |
| --- | ---: | ---: | ---: |
| `host-support` | 2 | 934 | 0 |
| `omega/application` | 80 | 10,409 | 0 |
| `omega/build-system` | 53 | 14,913 | 1 |
| `omega/compilation/compiler` | 93 | 40,489 | 5 |
| `omega/compilation/native-compiler` | 22 | 5,393 | 5 |
| `omega/compilation/pipeline` | 291 | 331,667 | 11 |
| `omega/compilation/products` | 27 | 4,108 | 4 |
| `omega/compilation/representations` | 326 | 188,428 | 18 |
| `omega/compilation/target-description` | 132 | 44,816 | 0 |
| `omega/compilation/verification` | 95 | 42,946 | 1 |
| `omega/host-support` | 33 | 4,755 | 0 |
| `omega/interpreter` | 61 | 21,216 | 4 |
| `omega/packages` | 612 | 102,119 | 7 |
| `psi/compilation/access-admission` | 8 | 3,823 | 0 |
| `psi/compilation/layout-planning` | 1 | 121 | 0 |
| `psi/compilation/pipeline` | 616 | 478,846 | 5 |
| `psi/compilation/proof-admission` | 41 | 61,804 | 0 |
| `psi/compilation/representations` | 217 | 218,020 | 0 |
| `psi/compilation/terminal-installation` | 9 | 10,018 | 0 |
| `psi/evaluation` | 15 | 5,703 | 0 |
| `psi/foundation` | 30 | 15,162 | 0 |
| `psi/interpreter` | 19 | 63,459 | 0 |
| `psi/runtime` | 11 | 11,634 | 0 |
| `test-support` | 8 | 872 | 0 |

**Gaps to trace first.** Psi terminal-installation serves interpretation, compiler evaluation, and native lowering; Psi artifact-evaluation reads accepted code and supplies; target-description feeds target facts into Omega; and build scripts affect compiler ID and bundled-library ownership. Inspect callers, features, and generated inputs for each before assigning stage owners. A zero in the ledger column marks an inventory gap, not a violation. [Installation consumers][line-installation] · [Evaluation contract][line-evaluation] · [Compiler build identity][line-build] · [Package build inputs][line-package]

- [ ] **Reconcile line ranges.** Assign every in-scope file on parent and candidate an owner and disposition, splitting mixed files into contiguous ranges (covering lines 1 through end with no gaps or overlaps, including tests, generated blocks, comments, and blanks). Record path, blob, range, class, owner, and evidence; for out-of-scope files, note why and list any remaining production callers.
- [ ] **Trace areas outside numbered stages.** Audit Psi representations, admission, evaluation, interpreter, runtime, and foundation, plus Omega target-description, verification, packages, host support, and CLI. Separate producers, consumers, independent verifiers, fixtures, and inert data, recording dependency directions and line ranges.
- [ ] **Account for build-time code.** Map build scripts, proc macros, generated Rust, environment features, and bundled-library discovery to consuming configs, recording inputs and reviewed outputs whenever generated code affects production. Classify the submodule and binary assets by actual compiler dependency before expanding scope.
- [ ] **Enforce candidate comparison.** Regenerate the physical inventory on the candidate, recheck ranges on every new or modified blob, track moves/deletions, and review config-specific behavior separately. Physical line coverage does not close behavior or test checks.

### Account for every public route

- [ ] Source checking and declaration-only products, including incomplete work and a real refusal.
- [ ] Authored source, package import discovery, reused syntax pages, generated Build revisions, and child compilation accounting.
- [ ] Ordinary native build from Published Psi in memory, with Psi file I/O and round-trip decoding disabled.
- [ ] Explicit save/load and standalone native build without source files, source crates, or Build session—covering tampered bytes and host approval tied to the exact producer and artifact.
- [ ] Psi interpretation, native execution, combined execution, runtime-only entry, and running retained products.
- [ ] Published-file inspection, named validation, replay, embedding APIs, and saved permissions—including untrusted inspection and refused native execution of the same file. At `31ce285e0e76`, the independent Windows Console receiver covers authorized native/Psi runs, missing installation, wrong package owner, and bad host pin; see the current-work table for stock CLI status.
- [ ] Target-scoped checks, package/component builds, exports, foreign adapters, independent component permissions, and install/write failure at a protected path.
- [ ] Every extra production entry point found by caller tracing, each with a real caller, a reachable pass or documented refusal, and a negative test at its own boundary.

### Focused tests by layer

Pick the row for the contract you are changing (Omega rows follow execution order). Links open each test and commands run it from the Windows worktree. Compile-check the consumer while moving code, then run the named test once the contract settles; see the checklist below for remaining evidence needed to close each stage.

These tests span different pipeline slices: CLI admission runs the full CLI, publication drops upstream owners, and placement tests the adapter call field directly. Record how inputs were produced, the output or refusal, and the downstream caller before calling a stage independently tested.

#### Psi from source through publication

| Layer | What the test checks | Run one test |
| --- | --- | --- |
| 00 · Files → tokens | Report the earlier source error when parallel jobs finish out of order [Test](source-rust/subsystems/compiler/source-to-psi/pipeline/00_source-files-to-tokens/tests/source_batches.rs#L79) | `mbx test --locked -p source-lexer --test lexing_source_batches lexing_preserves` |
| 01 · Tokens → syntax trees | Read syntax names after dropping token and source rows [Test](omega-rust/psi/compilation/pipeline/01_tokens-to-syntax-trees/tests/unit/source_parsing.rs#L243) | `mbx test --locked -p source-parser --lib syntax_names` |
| 02 · Syntax trees → resolved trees | Keep declaration slots and reject missing or duplicate declarations [Test](omega-rust/psi/compilation/pipeline/02_syntax-trees-to-symbol-resolved-trees/src/constants/receiving_applications.rs#L315) | `mbx test --locked -p syntax-trees-to-symbol-resolved-trees --lib selected_inputs_keep` |
| 03 · Resolved trees → typed trees | Keep a boundary parameter's qualification in its typed header [Test](omega-rust/psi/compilation/pipeline/03_symbol-resolved-trees-to-typed-trees/src/bodyless_headers_tests.rs#L6) | `mbx test --locked -p symbol-resolved-trees-to-typed-trees --lib a_bodyless_boundary` |
| 04 · Typed-tree preparation | Report the requested pass when nothing handles it [Test](source-rust/subsystems/compiler/source-to-psi/pipeline/04_typed-trees-to-prepared-typed-trees/src/preparation.rs#L308) | `mbx test --locked -p typed-trees-to-prepared-typed-trees --lib requested_work` |
| 05 · Typed trees → Psi | Lower record operands in source order and build the record once [Test](omega-rust/psi/compilation/pipeline/05_typed-trees-to-terminal-psi/src/tests.rs#L2613) | `mbx test --locked -p typed-trees-to-terminal-psi --lib a_record_literal` |
| 06 · Lowered-form checker | Accept a NUL-free or ASCII prefix and reject one that may split UTF-8 [Test](omega-rust/psi/compilation/pipeline/06_terminal-psi-to-checked-terminal-psi/src/tests/byte_domains.rs#L715) | `mbx test --locked -p terminal-psi-to-checked-terminal-psi --lib removing_a_domain_keeps` |
| 07 · Checked program → Published Psi | Publish the checked module after dropping typed source and checker [Test](omega-rust/psi/compilation/pipeline/07_checked-terminal-psi-to-published-psi/src/accepted.rs#L844) | `mbx test --locked -p checked-terminal-psi-to-published-psi --lib publication_survives` |

#### Omega admission and target lowering

| Layer | What the test checks | Run one test |
| --- | --- | --- |
| 01 · compilation request → admitted inputs | Tie host trust to the exact artifact requested by the publisher [Test](omega-rust/omega/compilation/pipeline/01_compilation-request-to-admitted-inputs/src/lib.rs#L275) | `mbx test --locked -p compilation-inputs --lib provider_admission_binds_host_trust` |
| 02 · provider demand → selected execution | Use the default calling policy only when no exact application exists [Test](omega-rust/omega/compilation/pipeline/02_provider-demand-to-selected-execution/src/provider_execution_inputs.rs#L502) | `mbx test --locked -p provider-demand-to-selected-execution --lib native_default` |
| 02 · target-bound program → abstract operations | Require full-module scalar work when no execution scope is selected [Test](source-rust/subsystems/compiler/psi-to-native/pipeline/02_target-bound-program-to-abstract-operations/src/selected_input.rs) | `mbx test --locked -p target-bound-program-to-abstract-operations --lib raw_native` |
| 04 · abstract operations → abstract operations | Keep block ownership when optimization drops a node [Test](omega-rust/omega/compilation/pipeline/04_abstract-operations-to-abstract-operations/src/abstract_optimization/control_flow_analyses_tests.rs#L283) | `mbx test --locked -p abstract-operations-to-abstract-operations --lib optimized_publication` |
| 05 · abstract operations → target operations | Keep scalar operands and require the exact accepted fact [Test](source-rust/subsystems/compiler/psi-to-native/pipeline/04_abstract-operations-to-target-operations/src/preparation/legalization/instruction.rs#L1128) | `mbx test --locked -p abstract-operations-to-target-operations --lib retained_scalar_execution` |

#### Omega instructions, register allocation, frames and encoding

| Layer | What the test checks | Run one test |
| --- | --- | --- |
| 06 · target operations → selected instructions | Preserve write-only access and reject wider access [Test](omega-rust/omega/compilation/pipeline/06_target-operations-to-selected-instructions/src/instruction_selection/selection.rs#L932) | `mbx test --locked -p target-operations-to-selected-instructions --lib field_storage_access` |
| 07 · selected instructions → selected instructions | Require a known storage type fitting the scalar before materializing it [Test](omega-rust/omega/compilation/pipeline/07_selected-instructions-to-selected-instructions/src/selected_rewrites/literal_fold_rewrites.rs#L3918) | `mbx test --locked -p selected-instructions-to-selected-instructions --lib scalar_materialization_requires` |
| 08 · selected instructions → register homes | Pick an allowed recovery candidate for incompatible register homes [Test](omega-rust/omega/compilation/pipeline/08_selected-instructions-to-register-homes/src/allocation/assignment.rs#L2088) | `mbx test --locked -p selected-instructions-to-register-homes --lib incompatible_interval` |
| 09 · register homes → post allocation machine | Keep the baseline instruction when a later instruction reads its flags [Test](omega-rust/omega/compilation/pipeline/09_register-homes-to-post-allocation-machine/src/machine/optimization.rs#L794) | `mbx test --locked -p register-homes-to-post-allocation-machine --lib a_later_flag` |
| 10 · post allocation machine → framed machine | Reject a frame larger than the supported displacement [Test](omega-rust/omega/compilation/pipeline/10_post-allocation-machine-to-framed-machine/src/frame_layout.rs#L1148) | `mbx test --locked -p post-allocation-machine-to-framed-machine --lib frames_past` |
| 11 · framed machine → bound framed machine | Match a guard to the handler at its claimed placement [Test](omega-rust/omega/compilation/pipeline/11_framed-machine-to-bound-framed-machine/src/lib.rs#L98) | `mbx test --locked -p installation-binding --lib a_guard_must` |
| 12 · bound framed machine → selected form encoding | Reject a syscall paired with another selection record [Test](omega-rust/omega/compilation/pipeline/12_bound-framed-machine-to-selected-form-encoding/src/row_encoding.rs#L1280) | `mbx test --locked -p native-encoding --lib system_call_encoding_rejects` |

Stages 07–10 accept only the immediately preceding stage's output; their compile-fail doc tests try passing bare instruction, allocation, or machine records (`mbx test --locked --doc -p selected-instructions-to-selected-instructions -p selected-instructions-to-register-homes -p register-homes-to-post-allocation-machine -p post-allocation-machine-to-framed-machine`). The native publication fixture tests both valid and audited runs: target lowering packages instructions, private refs, and semantic facts; selection attaches accepted installations; rewriting, allocation, and machine lowering carry that immutable record; and frame publication checks selected refs and derives emission facts. The dependency checker limits who can create or open the record, while the driver may keep originals for requested audits.

#### Omega layout, objects, images and installation

| Layer | What the test checks | Run one test |
| --- | --- | --- |
| 13 · selected form encoding → resolved layout | Catch conflicting fallthrough constraints [Test](omega-rust/omega/compilation/pipeline/13_selected-form-encoding-to-resolved-layout/src/order_suite.rs#L257) | `mbx test --locked -p selected-form-encoding-to-resolved-layout --lib ordinary::tests::conflicting_or_cyclic` |
| 14 · resolved layout → resolved layout | Recompute layout and keep the shorter eligible branch [Test](omega-rust/omega/compilation/pipeline/14_resolved-layout-to-resolved-layout/src/x86_branch_relaxation.rs#L1080) | `mbx test --locked -p resolved-layout-to-resolved-layout --lib eligible_near` |
| 15 · resolved layout → placed functions | Check offset, alignment, and unresolved operand of an adapter call [Test](omega-rust/omega/compilation/pipeline/15_resolved-layout-to-placed-functions/src/entry_placement.rs#L181) | `mbx test --locked -p function-layout --lib closed_call_fields` |
| 16 · placed functions → objects | Keep separate callback placements and fixup coordinates [Test](omega-rust/omega/compilation/pipeline/16_placed-functions-to-objects/src/relocation_free_object/mod.rs#L1420) | `mbx test --locked -p object-file --lib saved_object` |
| 17 · objects → image | Patch a signed displacement at its limit and reject one past it [Test](omega-rust/omega/compilation/pipeline/17_objects-to-image/image/tests/relocation_rejections.rs#L190) | `mbx test --locked -p image --test relocation_rejections x86_64_rel32_patches` |
| 18 · finished products → installed files | Require agreement between package and executable receipts [Test](omega-rust/omega/compilation/pipeline/18_finished-products-to-installed-files/src/package_path_tests.rs#L100) | `mbx test --locked -p product-publication --lib package_path` |

#### Scope selection and physical evidence

| Contract | What the test checks | Run one test |
| --- | --- | --- |
| Native execution scope | Keep callback body, registration, and boundary requirement only for the entry reaching them [Test](source-rust/subsystems/compiler/psi-to-native/pipeline/01_admitted-native-inputs-to-target-bound-program/execution-scope/src/tests.rs) | `mbx test --locked -p native-execution-scope --lib emission_records` |
| Framed instruction origins | Reject substituted boundary sources or scratch slots [Test](omega-rust/omega/compilation/pipeline/10_post-allocation-machine-to-framed-machine/src/boundary_settlements.rs#L308) | `mbx test --locked -p post-allocation-machine-to-framed-machine --lib boundary_sources` |

The Windows CLI admission test saves and reopens the program with the host's pinned package lock: `mbx test --locked -p omega --test named_psi_inspection reopened_program_uses`. [CLI test](source-rust/application/tests/commands/psi/named_psi_inspection.rs)

**Windows evidence.** All 28 table tests and the CLI admission test passed on Windows. The direct admission test verified missing host trust, authorized readback, and substituting a different artifact with equal semantics; all-target Clippy passed for the admission crate.

**Evidence still needed.** Native planning's two-entry test checks callback selection and boundary demand, but still needs an emitted image when the unsupported callback is dormant and the exact refusal when reached. Instruction rewriting's test covers one scalar rewrite and still needs threshold and register-preservation tests. Placement's test covers one call field; integrated review must also carry program and producer identity through object and image construction.

The CLI supports three validators: `TargetOperationCorrespondence` (compares target ops to optimized input), `FixedFrameCorrespondence` (checks fixed-frame output against allocation, encoding, and layout inputs), and `SelectedInstructionRewriteReplay` (checks rewrite repeatability). Pass `--validator <name>` for one or `--every-validator` for all applicable checks; the report separates passing checks from inapplicable ones with reasons. [Registry](omega-rust/omega/build-system/orchestration/src/project/stage_validators.rs#L29)

### Account for each proposed transformation

Each box covers the production caller, input/output types, invariant, charged work, and receiving stage. Historical Omega numbers and provisional splits are in the [Omega table](#proposed-omega-stages); record the final directory name once ownership is proved.

**Psi**

- [ ] Source files → tokens. Keep per-file token buffer reuse and lex-error precedence.
- [ ] Tokens → syntax trees. Verify authored spellings, scope, and exact-byte page reuse.
- [ ] Syntax trees → symbol-resolved trees. Account for candidate IDs and deferred occurrences.
- [ ] Symbol-resolved trees → typed trees. Run dormant/activated body twins and decide whether resolution and typing share one stage.
- [ ] Typed trees → typed trees. Verify preparation, evaluation, refusal, and exact work at the budget limit.
- [ ] Typed trees → Terminal Psi. Carry the requested body list, proofs, reach, and source locations into checking.
- [ ] Terminal Psi → checked Terminal Psi. Compare pass, refusal, and incomplete work on the exact module.
- [ ] Checked Terminal Psi → Published Psi. Drop the typed owner before publication, keep empty-selection success and nonempty-selection refusal, and test optional file encoding separately.

**Omega**

- [ ] Native invocation → admitted program. Freeze target inputs and host permissions; test cross-paired artifact and producer.
- [ ] Admitted program → target-bound program. Trace chosen provider, transitive requirements, and exact ABI plan.
  - On Windows, the checked stdlib process-exit provider reaches the authenticated core primitive, picking the kernel32 import and its single 32-bit arg. The Console regression passed with the repo library, and the saved exit-7 program ran without source; the provider-dependent saved Console file still fails with an empty Windows installation.
- [ ] Target-bound program → abstract operations. Read frozen choices and check the generated entry.
- [ ] Abstract operations → abstract operations. Document each pass, its invariant, and budget.
- [ ] Abstract operations → target operations. Compare proof checks, chosen providers/ABIs, and emitted bodies on pruned vs. reachable callback twins.
- [ ] Target operations → selected instructions. Keep effects and symbolic refs for reached handlers, bridges, and adapters.
- [ ] Selected instructions → selected instructions. Test rewrite thresholds and verify preserved registers and effects.
- [ ] Selected instructions → register homes. Verify allocation, spills, and frame requirements.
- [ ] Register homes → post-allocation machine. Measure reachable physical bodies and frame recipes.
- [ ] Framing and handler binding. Assign stage owners and test placement, cycles, and stack thresholds; add a new form to the map if needed.
- [ ] Framed and bound program → encoding. Cover every body, bridge, entry, and helper.
- [ ] Encoding → resolved layout. Verify placement, alternatives, and fixups.
- [ ] Resolved layout → resolved layout. Test branch relaxation and distance thresholds.
- [ ] Resolved layout → objects. Finalize sections, symbols, imports, relocations, and private refs.
- [ ] Objects → image. Bind semantic checks to final byte ranges and finish publication and installation at their owners.

### Close each observed side input

Use the source links and falsifying tests in the [side-input table](#close-the-side-inputs). The four experiments settle resolution/typing, lowering, callable closure, and handler binding; log counterexamples and owners in the [experiment record](#next-session).

- [ ] Native proposal, artifact, policy, scalar/address model, imports, and installation assumptions—verify producer, target, and last reader.
- [ ] Handler measurement and four-argument installation binding—swap a measurement or placement and test the exact threshold.
- [ ] Root and private callable planning—test transitive reach with an unsupported callback pruned vs. reachable.
- [ ] Imports and private refs attached after object construction—swap or drop an import and fail the last object before installation.
- [ ] Grant selection in shared native-effects—test wrong-owner, wrong-application, duplicate, and missing grants.
- [ ] Runtime reconstruction and file installation—test retained-image and Psi-only routes, plus failed writes with no receipt.
- [ ] Image emission receiving Terminal Psi, provider plans, and physical originals separately—mutate an occurrence or final byte range and verify refusal.
- [ ] Runtime provisions attached after product creation—reject edits from another build.
- [ ] Replay and validation keeping earlier forms—compare ordinary vs. validated output, reject mismatched originals, and run the verifier without producer callbacks.

### Verify the candidate and reconcile the map

- [ ] Record matching-host results separately for **linux_x86_64**, **linux_arm64**, **macos_arm64**, and **windows_x86_64**, comparing direct and authorized saved-file builds to the parent on pinned fixtures (output, exit code, deterministic bytes, refusals, work).
- [ ] Verify source-only fixtures for streaming, error order, generated revisions, and budgets, noting target coverage where results depend on target input.
- [ ] Run clean native-only builds and boundary checks across supported features and targets. Compile-fail clients must fail to import earlier producers, forge successors, or inject unproduced facts. Apply the [adjacent-stage isolation check](#the-rule-for-every-compiler-change) to every public stage (including same-form passes) and link caller, isolation test, and dependency/API checks to each row.
- [ ] Re-run the independent inventory on the candidate merge tree, listing one-sided diffs (discovered vs. mapped callers, ledger vs. classified items, map arrows vs. code transitions, claimed routes vs. tests) and resolving or scoping every gap. Matching totals alone can hide a missing item and an extra one.
- [ ] Update the architecture map, stage directories, contract ledger, rulings, questions, Atlas registry, diagram metadata, and files listed in [what this plan replaces](#what-this-plan-replaces). Rebuild the map and trace one Console call across both pipelines, confirming both direct and optional file routes appear.
- [ ] Log every remaining failure, exclusion, missing host run, and unverified positive in the [resume point](#next-session) so nothing stays hidden across handoffs.

## First reviewable slice: native entry declaration custody

Test one fact on one Linux x86-64 program with a native entry: which authenticated declaration owns the selected entry schema. On the parent, Omega's publication constructor queries the frontend's `source_selections()` and caches the result by declaration ID, and executable setup reads that cache to resolve the entry calling plan. Dropping source after construction only hits the cache and misses the dependency. [Current projection][published] · [Production reader][pilot-entry-reader]

1. Capture the parent's chosen declaration, ownership, entry calling plan, binary result, and exact diagnostics on the negative fixture, confirming it hits the production reader.
2. Check whether Published Psi already carries enough authenticated data to answer that question; if not, identify the missing fact and producer while keeping host approval, target bindings, and unused-entry refusals intact.
3. Route the consumer through the new handoff, disabling the frontend selection service **before Omega builds or reads entry metadata**. Compare valid declaration and calling plan with the parent, test a missing or substituted declaration for refusal at the right boundary, and run the Linux binary as a regression check.
   If construction still needs a source owner for other fields, isolate just entry-ownership extraction, list the remaining dependencies by name, and limit the claim to that field.
4. Pause for review with old/new call paths, minimal diff, and a parent/candidate table with reproducible commands. An unchanged binary backed by another driver arg, context lookup, or source callback fails review. Record any wire-format decision before widening the slice.

This checkpoint sits on the migration branch and proves one declaration handoff; provider-demand closure, full source-free native builds, and other targets keep their own checklist items.

### Review record for the Linux entry

Parent is `aa8030676ef29dd7506dbb2111e4f1ae57e81004`; verified compiler commit is `8c8a6933f62bd6b5c5c9a0377e53130edd67f48a` (Git tree `4f199332c1ba63b8de1a151875f7705e070049f9`). Local runs used `be9c27692505e7a79fc4fcba3e0a430c6d907495` (re-committed for GitHub email privacy, identical tree ID); the branch adds this handoff in a doc commit. [Local checkout instructions](#local-agent-handoff)

| Boundary | Pinned parent | Candidate |
| --- | --- | --- |
| When Psi publishes a portable program | Keeps the source selection service beside the artifact. | Reads authenticated ownership for each entry-schema declaration (keeping its owner or refusal) and publishes those results in memory. |
| When Omega constructs its publication | Queries the selection service to rebuild an entry table. | Keeps the exact entry metadata from Psi; executable setup still looks up by schema ID. |
| When Omega resolves the entry | Uses the schema owner with the target binding and declaration permissions. | Uses Psi's owner with the same binding and permission checks. |

**Acceptance results recorded November 18, 2026.** Both trees ran on Linux x86-64 (GNU host, default features, identical scalar source, Build file, and library), driving the real entry selection, ownership reader, and calling-plan resolution functions, with image emission through the CLI.

| Observation | Parent `aa8030676ef2` | Candidate `8c8a6933f62b` |
| --- | --- | --- |
| Selected entry schema and owner | ID 734, `toolchain-contract::LinuxX86_64Application`, `ToolchainContract` | Identical |
| Substitute the selected machine's declaration for the schema | `selected declaration has no authenticated source custody` | Identical |
| Semantic and physical calling applications | 31,542 bytes of raw plan text, SHA-256 `af34dbdd9690ab2cc3d068639a8b365292302a45da5616902b2ad6d417fecd9c` | Byte-identical |
| Complete plan, including storage | Ordered map comparison SHA-256 `45535c63cb844e5c62ed8aab9910542099d022607f57ee5e9911a59e04d7c826` | Identical keys, values, and ordered sequences |
| Scalar executable and execution | 65,536 bytes, SHA-256 `2144b478b5defe4655ee74336b27f3b99e36c387404f6bc175972304c7dec83c`. Exit 0, empty output. | Byte-identical. Exit 0, empty output. |
| Release frontend selections before Omega lookup | Parent bridge queries source selections to build the entry table. | Confirmed bridge retains Psi's metadata allocation and the weak selection ref expires before lookup; positive, refusal, and calling-plan checks passed. |

The parent also ran Console with exit 0 in Psi and native; candidate comparison used the scalar binary. Full workspace tests, saved-file route, other targets, and provider-demand closure stay open. Cold candidate CLI build took 13m 22s (2 jobs, 83 misses); building both targeted tests warm took 5.17s and running them took 32.23s and 33.27s (keep the permanent test as the edit-loop check). All-target Clippy passed for `omega`, `terminal-psi`, `source-compiler`, and `portable-publication` in 2m 31s (`-D warnings`).

**Fixture selection.** The ownership test uses `tests/fixtures/calls/run/scalar_contract_route_exit/main.omg`, which binds the Linux entry directly (the parent also ran `samples/cli/basics/cli_mvp/main.omg`, which pulls stdlib through Build). Running Console through bare `orchestration::check_source` failed on the parent with `dependency requests require coordinator settlement before Product compilation` because only the CLI runs package resolution; the regression test therefore uses the standalone scalar fixture.

**Review scope.** The serialized schema stores a declaration ID and optional package ID, which does not cover every owner variant (such as `ToolchainContract`), so Psi stores the authenticated result in memory and preserves the parent refusal when source selection is absent. The test checks a substituted declaration, not saved-file loading. Omega's bridge still reads artifact, evidence, and application presence from source publication, keeps a weak owner ID for cross-pairing checks, and reads source selections separately for provider demand.

**Reproduce on Linux x86-64.** Use the repo's qualified `mbx` (`mbx 1.29.2-omega.1`, `nightly-2026-09-04`, dev/test opt-level 1, debug 0, incremental off). Tree IDs: scalar fixture `3e7fdd8af4972fe7a3ba1c6ae4c1b03b7988ca06`, Console `2ad20517bc98221b66c041ab233e938725474daa`, bundled library `04a3cbef3a6a053200594fb29ff5070331dc0c77`.

```bash
export CARGO_PROFILE_DEV_OPT_LEVEL=1 CARGO_PROFILE_TEST_OPT_LEVEL=1
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 CARGO_INCREMENTAL=0
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
mbx build --locked -p omega
# OMEGA_BIN names the debug/omega produced by this build.
"$OMEGA_BIN" --target linux_x86_64 --build-dir "$OUT/product" tests/fixtures/calls/run/scalar_contract_route_exit/main.omg
"$OUT/product/omega-program"
sha256sum "$OUT/product/omega-program"
```

To compare complete calling plans directly, save the observer below as `omega-rust/omega/application/tests/entry_slice_observation.rs` in each worktree, set `ENTRY_SLICE_RESULT` to a unique absolute prefix, and run `mbx test --locked -p omega --test entry_slice_observation -- observe_selected_entry --exact`. Compare `.subject` files with `cmp`. Semantic and physical calling applications match byte-for-byte in the raw dump; the attached storage plan includes one unordered `HashMap<Box<str>, ProviderIdentityId>` in `declaration-contracts/src/service_surface.rs`, so sort just those rows with the script below before running `cmp` on `.ordered-plans`. Delete the temporary observer afterward; the permanent test is `mbx test --locked -p omega --test native_entry_custody`.

<details>
<summary>Parent and candidate observer</summary>

```rust
// Temporary observation harness compiled against both trees, without changing production code.
#[test]
fn observe_selected_entry() {
    use std::path::PathBuf;
    std::thread::scope(|scope| {
        compiler::checked::spawn_compile_worker(scope, || {
            let main = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .ancestors()
                .nth(3)
                .unwrap()
                .join("tests/fixtures/calls/run/scalar_contract_route_exit/main.omg");
            let checked = orchestration::check_source(
                &mut compiler::CompilationSession::default(),
                compiler::CheckedCompileRequest::new(&main, Some("linux_x86_64")),
            )
            .result
            .unwrap_or_else(|failure| panic!("{:?}", failure.into_diagnostics()));
            let published = checked.into_published().unwrap();
            let program = published.program();
            let selection = products::PublishedNativeEntry::for_program(
                program.artifact(),
                published.execution(),
            )
            .unwrap();
            let schema = selection.schema_declaration();
            let name = program
                .artifact()
                .semantic_module()
                .identities
                .text(schema)
                .unwrap();
            let custody = program.entry_schema_custody(schema).unwrap();
            let module = program.artifact().semantic_module();
            let contract = module.program_entry_contract("linux_x86_64").unwrap();
            let other = module
                .machine(contract.entry)
                .unwrap()
                .declaration
                .as_ref()
                .unwrap()
                .semantic_declaration;
            assert_ne!(schema, other);
            let refusal = program.entry_schema_custody(other).unwrap_err();
            let binding = selection
                .binding_role()
                .and_then(|role| published.package_inputs().accepted_semantic_binding(role));
            let entry = selection
                .settle_calling_plans(
                    custody,
                    binding,
                    published.package_inputs().declaration_permissions(),
                )
                .unwrap();
            let plans = entry.calling_plans().expect("both native calling plans");
            let prefix = std::env::var("ENTRY_SLICE_RESULT").unwrap();
            std::fs::write(
                format!("{prefix}.subject"),
                format!("{schema:?}\n{name}\n{custody:?}\n{refusal}\n"),
            )
            .unwrap();
            std::fs::write(format!("{prefix}.plans"), format!("{plans:#?}\n")).unwrap();
        })
        .unwrap()
        .join()
        .unwrap();
    });
}
```

</details>

<details>
<summary>Reproduce the full plan comparison</summary>

Save as `order_slots.py` and run `python3 order_slots.py parent.plans candidate.plans` followed by `cmp parent.ordered-plans candidate.ordered-plans`. The parser fails if the map shape changes. Every key, value, ordered sequence and surrounding byte is preserved.

```python
import re
import sys
from pathlib import Path

for argument in sys.argv[1:]:
    path = Path(argument)
    data = path.read_text()
    start = "                    slots: {\n"
    end = "                    },\n"
    assert data.count(start) == 1, "expected one provider identity lookup table"
    before, table = data.split(start)
    entries, after = table.split(end, 1)
    rows = re.findall(r'^                        ".*": ProviderIdentityId\(\n                            \d+,\n                        \),\n', entries, re.M)
    assert rows and "".join(rows) == entries, "unexpected lookup-table shape"
    path.with_suffix(".ordered-plans").write_text(before + start + "".join(sorted(rows)) + end + after)

```

</details>

### Windows provider comparison

Ordinary builds need the package owner of the schema that chose a calling policy. Psi knows that owner before publishing code; on the parent, Omega rebuilt it from source selections during native provider setup.

| Source at `aa8030676ef2` | What the code establishes |
| --- | --- |
| `operations/lowering/src/selection_questions.rs:1268` and `operations/production/src/source_selection_publication.rs:1664` under Psi source compilation | Validates the symbol, reads its package or source origin, and records its ID, owner, and Build/Product role. |
| `operations/lowering/src/calling_publication.rs:384` | Portable calling requests name the schema by declaration ID; each instance names full application, policy, and signatures. |
| Omega `02_portable-publication/src/provider_demand.rs:42` and Psi `terminal-installation/src/selection_questions.rs:33` | Native demand and inspection share one projection: join artifact declarations to Product selections, keep conflicting owners as refusals, and bind to artifact and invocation. |
| Omega `03_native-program-planning/src/provider_execution_inputs.rs:231` | Joins declaring application to reached requirement, passes requester and package permission scope to policy checks, and evaluates the ABI signature (provider and policy machine differ from schema requester). |
| Omega `compilation/compiler/src/execution_settlement.rs:158` and `compilation/compiler/src/terminal/provider_execution.rs:20` | Both normal compilation and inspection require this handoff; target bindings, dependency permissions, and accepted package approval each have an independent producer. |

The first provider comparison runs the `compiler` integration test `a_completed_plain_binding_keeps_its_receipt_and_calling_identity`, reaching a real Console write through a dependency Build, checking the selected method, and rejecting substituted locators or ABIs. A follow-up control must read the schema owner after releasing source and reject a mismatched artifact; this test alone does not prove standalone native builds.

At `fbf9dfa73ed5`, Psi outputs calling declaration owners and drops source selections and Build companions, and Omega verifies precomputed programs by exact artifact allocation. The Windows scalar binary matched the reference byte for byte and exited 0. The entry test dropped typed source, rejected a second build with equal semantics, and resolved the original entry. On Windows, reference and candidate both accepted the dormant dependency and refused the overflow in `bump` when checked directly or via a helper (using explicit `linux_x86_64` because the fixture binds Linux entry). Both long Console runs were stopped during refactoring and remain open.

```sh
mbx test --locked -p compiler --test target_supply -- a_completed_plain_binding_keeps_its_receipt_and_calling_identity --exact
```

The Windows workstation runs pinned Rust nightly and `mbx 1.29.2-omega.1` (default features, dev/test opt-level 1, debug 0, incremental off, Idle priority, 24 jobs, CPUs 8–31).

The Windows parent fixture is blob `83d1ec96cfdf29ece7ee481ce7934f1e4bfb05bc` with library tree `04a3cbef3a6a053200594fb29ff5070331dc0c77`; the test binary built in 4m 11s. Windows declares raw write in `WindowsConsoleIo: Calling<WindowsX64ScalarCalling>`, where declaration and policy are separate inputs to the calling plan.

Earlier parent runs used the Linux x86-64 VM for dependency tests and ran the scalar fixture on the arm64 Mac mini (using a local cache because its external volume was unmounted) and Windows VM. The table holds parent baselines; Linux arm64 runs wait until the candidate passes on Windows.

| Parent fixture and matching host | Measured result |
| --- | --- |
| `scalar_contract_route_exit`, Windows x86-64 workstation | Reference `37b94b326af6bfbd873cd8cb7d526b882cb91857` adds CLI access to Windows stdin on parent `aa8030676ef2`. Built a 1,536-byte PE (SHA-256 `7ca15b52cf0df716aa82b7801b5440b3014b4f15ed7168b65674a36cfb21b2d6`), exit 0, empty stdout/stderr. Fixture `3e7fdd8af4972fe7a3ba1c6ae4c1b03b7988ca06`, library `04a3cbef3a6a053200594fb29ff5070331dc0c77`. Clippy passed for `bounded-process`; CLI private-observation test passed exact-byte, refusal, and failed-spawn cases. |
| `scalar_contract_route_exit`, Darwin arm64 | Parent `aa8030676ef2` built an arm64 Mach-O (SHA-256 `26e2ff84e32795b6068f7af864bd97e6edcb10fd38a2acde0f1f5d2760050fa0`), exit 0, empty stdout/stderr on Mac mini. Fixture `3e7fdd8af4972fe7a3ba1c6ae4c1b03b7988ca06`, library `04a3cbef3a6a053200594fb29ff5070331dc0c77`, Rust `a69a63265`, mbx `1.29.2-omega.1`, 6 jobs. Candidate direct and saved-file comparisons stay open. |

The contract comparison script lists every added, removed, and changed row. At the entry checkpoint, 6 entry-metadata rows moved from Omega to Psi, 4 rows were added (Psi constructor, declaration-ownership import, producer, Omega re-export), 2 Omega rows changed, and 1,738 stayed identical. An independent Git tree listing matched all 40,692 parent paths and 40,696 checkpoint paths to their object IDs; final candidate and mixed-file ownership reviews remain open.

```sh
python3 tools/atlas/evidence/scripts/compare_pipeline_contracts.py aa8030676ef2 435b87a2b3bf
```

## Work order

Each step has a closing check and a stop condition; steps 1 and 2 rename no directories.

**Proposed size.** Both trees define 8 Psi stages and 14 Omega stages (two new, ten historical, objects, and image), replacing one Psi stage crate and ten numbered Omega directories. Acceptance compares native fixtures per target and source-only fixtures in their source configs. Before each step, estimate crates created/moved, test programs, and target builds, and follow the [host build budget](https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/wiki/development/build_slot.md).

| Step | Work | Closes when | Stop and return to the owner if |
| --- | --- | --- | --- |
| 0 | Pin the migration parent and record its source and combined-build baselines (toolchain, target, input hashes, bindings, budgets, flags, baseline failures, and nondeterministic fields). | Independent baselines and reproducible commands are saved for acceptance 5. | The parent fails a fixture it should pass, or two identical runs differ in a compared field. |
| 1 | **Inventory entry points.** For each public stage, record Rust input/output types, decision-bearing fields and producers, caller, next reader, and retained state—covering source, generated Build, checked/imported Psi, target-scoped checks, runtime-only, native, components, and validators. Place `00_compilation-inputs`, drivers, and `psi/foundation` crates, and list existing refusals. | Every row cites `file:line` at one commit, and counts come from a script under `evidence/scripts/`. | The inventory uncovers an unlisted side input (add its row first). |
| 2 | **Prove the four boundaries** on real code: deferred resolution/typing, target lowering from checked candidates and bindings to ABI plans, transitive callable closure after pruning, and symbolic handler binding. Merge stages or move closure/binding whenever a counterexample requires it. | Each experiment reproduces parent pass/refusal behavior (or documents a counterexample and passing revised owner), fixing both final stage lists here. | A counterexample alters program meaning, diagnostics, or charged work with no stage split preserving parent behavior. |
| 3 | **Publish the portable contract.** Check the three format crates, run the in-memory path with Psi file I/O and codec round-trips disabled, and save the same `.psi` for a source-free build (testing source deletion, fresh process, host approval/withdrawal, cross-paired producer/artifact, target swap, tampered bytes, and missing bindings). | Acceptance 1 passes. | Existing portable bytes omit a fact Omega needs (wire-format decision). |
| 4 | **Restore stage crates and callers.** Build both stage trees, crate boundaries, successor types, and shared-definition inventory together, keeping streamed file parsing and carrying the full retained callable list once demand closes. | Acceptance 2 and 3 pass, and final stage names match verified invariants. | A stage requires an input its predecessor does not produce. |
| 5 | **Delete bypasses.** Remove broad facades, earlier-form getters, side tables, late setters, and runtime reconstruction found in step 1 while preserving independent checks and atomic install failures. | Every row of the side-input table has a passing disproving test in tree. | — |
| 6 | **Enforce and reconcile.** Check dependency closures across Cargo features, target/build deps, and public APIs via `mbx xtask check-boundary`; compile negative clients trying to import producers, inject side inputs, or forge successors; update docs listed in [what this plan replaces](#what-this-plan-replaces). | Acceptance 4 and 5 pass. | — |

Steps 0–6 land in one migration PR with their regression tests and boundary checks, merging once callers, boundaries, and parent comparisons pass.

## Acceptance

1. **Portable independence.** For a target-independent program, drop the typed-source owner before publication, then drop the frontend and Build session. Run the ordinary build from in-memory Published Psi with an observer failing on any `.psi` file I/O or codec round-trip, verifying Omega emits the binary from supplied permissions and target inputs. Separately save that value once and load it in fresh native-only processes (with source, library source, and Build unavailable), checking it recovers the same canonical ID. Pass host approval, bindings, and binary deps per invocation: matching producer and artifact must succeed; withholding approval must block native build while inspection still works; substituting producer, tampering bytes, or dropping a binding must fail at its owning boundary. Compile the same file for `linux_x86_64`, `linux_arm64`, `macos_arm64`, and `windows_x86_64` and match emitted bytes (and host execution) against combined `omega`. A missing binding must refuse, never fall back to source.
2. **Source semantics.** Test per-file scratch reuse, error order, exact-byte discovery reuse, authored/generated body IDs, overload choice, scope swap, unused invalid declarations, incomplete proof, lowered-form refusal, exact budget, and one-unit-short budget (unrequested checks must not activate extra source). With empty Psi pass selection, verify one lowered-form check, evidence tied to the frozen program, and canonical byte output when saved; with nonempty selection, verify the pinned refusal and no artifact. Invalid unoptimized programs must still fail.
3. **Native semantics.** Compare chosen provider ID, ABI/entry, callback and handler demand, frames, branch thresholds, fixups, optimization, and object list. Run both transitive callback twins with a provider adding another requirement, tracking semantic checks, chosen providers/ABIs, and emitted bodies independently. Run handler stack-threshold twins. Verify target lowering maps portable requirements and selecting declarations to accepted target bodies and ABIs, refusing bindings from another program or target and catching mutated producer/target/program facts. Positives must include Console, nonzero exit, a chosen provider per host, nonempty linked layout, and reached entry bridges, exports, foreign adapters, and helpers; also test a multi-body app where the last private body fails before writing an image. [Export transport][export-transport] · [Foreign adapters][foreign-adapter]
4. **Public products.** Test source checking, native and Psi execution, loading published Psi, inspection, named validators, saved permissions, missing/unsupported provider errors, exported components, and protected output paths. Prove a working independently built component with real permissions before marking it verified, keeping earlier refusals until then.
5. **Independent regression baseline and closure.** Run the pre-migration parent and revised combined build on identical inputs and target configs. On parent passes, compare bytes, stdout/stderr, exit code, and charged work separately per route; on parent refusals, compare diagnostics, subject, precedence, and budget. Record any nondeterministic field and compare its structural fact. Parent source builds act as the reference for newly enabled standalone routes, while route-to-route equality checks source-free independence. Reconcile every ledger row to the merge tree with a real caller and positive/negative tests (or a justified data-only exception), run boundary checks and a clean native-only build, and compare any failure against the parent. Unexplained failures, imports, or unchecked routes stay open.

## Baseline evidence

Each row names the exact checked-out commit and proves behavior only for the recorded programs.

| Claim | Run | Commit the run checked out |
| --- | --- | --- |
| Real Console ran and all four host images matched pinned digests. | [Exact merge rerun][squash] | `5b223b02120b` (#4030 squash commit; workflow checks `git rev-parse HEAD`). |
| Target-supply tests and workspace Clippy passed. | [Target-supply checks][supply] | `ba6f2878314d` on the #4030 branch; its tree (`f83445b2e4ec`) differs from the squash tree (`a1fc9fc0bbbd`), so this covers the branch, not `main`. |
| Selected-provider fixture built and ran on four hosts. | [Native host runs][hosts] | Head of `work/compiler-linear-pipeline-host-proof`, `edc830ed21a3` (branch commit). |

The Linux entry slice ran on `aa8030676ef2` and `8c8a6933f62b`; full migration acceptance has not run on those commits or current `main`. Fresh-process builds from `.psi`, strict stage boundaries, and a source-built independent component remain *unverified*. [Earlier validation details](https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/atlas/plans/foundation-and-backend.md#compiler-verification)

The earlier [Console checkpoint][console] logs older commits, fixture inputs, and expected output; capture a fresh parent baseline for this migration.

## Architecture laws learned from repairs

These rules live here during the migration; repository-wide adoption needs an owner decision. The pinned root instructions already cover the Psi/Omega firewall and adjacent-stage rule. [Existing instructions](https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/AGENTS.md#L350-L395)

### Historical repairs and recurrence checks

Verified lessons from May–November 2026, paired with checks to catch recurrences in touched code.

| Law | What happened | What to check now |
| --- | --- | --- |
| **May · Preserve mutation and aliasing across calls.** | A call could mutate an owner while a view stayed live; the fix rejected that case and corrected inclusive-range overlap. [Repair](https://github.com/CathedralOS/Omega/commit/cbc11b4af2aa9ebe151351ea54242254a0358375) | Test indirect mutation and two ranges sharing an endpoint. |
| **June · Preserve the language contract when repairing a fixture.** | 22 samples failed the same exact-arithmetic overflow check; the fix declared their intended overflow domain. [Repair](https://github.com/CathedralOS/Omega/commit/e04afc24fd8bac879545388cee3a16be011d6062) | State intended semantics first, keep the exact-domain refusal, and test the fixed domain. |
| **July · Carry claim identity alongside origin.** | Added distinct permission-claim ID and origin so consumers know exactly which claim they act on. [Repair](https://github.com/CathedralOS/Omega/commit/6d2e46ee00b3bd84bc18825870d97cf1c7fe39e0) | Swap subject or producer while keeping similar origin info; verify the receiver refuses it. |
| **August · Make dependencies explicit at the use site.** | Package resolver ownership code replaced wildcard imports with explicit deps, showing which components read, checked, and published source. [Repair](https://github.com/CathedralOS/Omega/commit/244eadfe1c6dc949efa656d38bca088f1d6853ef) | Trace every decision-bearing input to its real producer, including parent-module imports. |
| **September · Keep occurrence identity across replay.** | Byte-store plans carried their source statement, but replay dropped that coordinate so mutable aliases could not rejoin their checked loan. [Repair](https://github.com/CathedralOS/Omega/commit/8b9593862eb3837f3c577344ab3c1fbe7f747eaa) | Test valid aliasing and a swapped loan root, recording which host ran it. |
| **October · Give every decision one producer.** | Stage 08 merged duplicated unresolved-field ownership checks so future edits cannot drift apart. [Repair](https://github.com/CathedralOS/Omega/commit/daf7ca5b3f7e0b49e90b8cdc6c61fe7b9ea74868) | Name the single producer and compare callers; keep independent receiver checks only for separate trust claims. |
| **November · Consume the current form.** | Native object construction kept stages 02 and 01 alive beside machine code; the fix narrowed normal inputs and retained earlier forms only for explicit validation. [Repair](https://github.com/CathedralOS/Omega/commit/3ee2ce1232cdfb7d8e8b22fa3d56e7cedd1fee6c) | Drop earlier owners on the ordinary path and test replay separately. |
| **November · Decode each language fact once.** | In the Omega-written compiler, lexer, resolver, and typer each reparsed integer digits; the fix forwarded the lexer's decoded value. [Repair](https://github.com/CathedralOS/Omega/commit/4b87bd928e4708f87302e12d88e1547d892efecc) | Vary base, separators, suffix, and overflow, checking downstream ID and value match the token. |

### Verification laws learned from the entry slice

Workflow rules addressing costs measured on November 18 (all acceptance requirements still apply). [Results and fixture details](#review-record-for-the-linux-entry)

| What slowed this run | Law for the next agent |
| --- | --- |
| Cold parent CLI build took 8m 40s (131 cache misses), yet that reference serves many candidates. | **Capture the parent once per config.** Check this board for revision, fixture/library trees, target, toolchain, flags, and hashes before rebuilding; rebuild only when inputs change or a result fails to reproduce. |
| Console took ~9 min on parent because Build runs stdlib package resolution; the scalar fixture binds Linux entry directly and emits a comparable binary. | **Pick the smallest fixture for the boundary.** State claim, reader, pass case, and refusal first; run Console only when a change affects Console or package resolution. |
| Editing an entry type in `terminal-psi` forced downstream rebuilds (13m 22s, 83 misses, 2 jobs). | **Check rebuild blast radius first.** Inspect downstream crates before editing widely shared types, keep one warm worktree/profile/cache, and log build time, misses, and jobs separately from test time. |
| Reusing warm CLI deps built both test binaries in 5.17s and ran the source-release test in 33.27s. | **Run focused tests once a stage contract settles.** Compile-check while moving code, run the named test when it decides acceptance, compare full plans and emit/run once at review, and reserve wider gates for checkpoints. |
| Raw debug dumps differed only in one Rust `HashMap`'s iteration order while key/value pairs and calling applications matched byte-for-byte. | **Compare contract ordering.** Keep sequence order and exact values, normalizing only genuinely unordered map fields, and keep the normalizer beside the baseline. |

### How a lesson becomes a law

Log recurrences (commit, caller, failing fixture) on the existing row. For a new failure mode, add a row naming the lost fact or permission, when it first became knowable, the affected reader, and a test that catches it. Apply the [pattern test](#how-to-recognize-a-recurring-boundary-problem) before generalizing across stages, mark suspected issues unverified until proved, keep superseded decisions beside old lessons, and prioritize rules that change code or reviews.

## What this plan replaces

- Record any difference between the final stage map and root instructions here for owner review; keep migration laws in this file.
- `omega-rust/pipeline.md` and `omega-rust/psi/compilation/pipeline/README.md`: every "stage 01" and `01_source-compilation` reference.
- `TASKS.md`: **PIPELINE-ARCHITECTURE-ENFORCEMENT**, which names "the connected 00–10 route".

## Next session

Start at [Current work and next action](#current-work-and-next-action), check the linked checklist row and experiment logs, and verify the checkout matches the recorded commit before trusting line numbers.

**Verified experiment.** Linux native entry declaration ownership passed on `8c8a6933f62b`: Psi produces it and Omega consumes it at executable setup. [Parent/candidate comparison and patch transfer](#review-record-for-the-linux-entry)

**Experiment record.** Append an entry whenever an experiment settles or changes stage ownership: question, parent/candidate SHAs, fixture and command, target and budget, observed results on both commits, chosen owner, next unresolved fact, and test/run link. Keep failed counterexamples and which assumption broke; if paused midway, log the last verified result and next check. A proposed test alone does not close a question.

```bash
git ls-tree -d --name-only aa8030676ef29dd7506dbb2111e4f1ae57e81004:omega-rust/psi/compilation/pipeline
git ls-tree -d --name-only aa8030676ef29dd7506dbb2111e4f1ae57e81004:omega-rust/omega/compilation/pipeline
```

[adopt]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/source_parsing.rs#L294-L338
[asm-tests]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/parsing/tests/unit/inline_assembly.rs#L6-L27
[audit]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/verification/published-objects/src/lib.rs#L146-L174
[bind]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/05_installation-binding/src/lib.rs#L79-L95
[bind-caller]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/native-compiler/src/pipeline.rs#L105-L124
[build-resume]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/compiler/src/checked/checking/build_continuation.rs#L634-L681
[callables]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/03_native-program-planning/src/callable_planning.rs#L169-L251
[callback-caller]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/native-compiler/src/realization/object_emission.rs#L54-L95
[codec-manifest]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/representations/terminal-psi/codec/Cargo.toml#L12-L17
[component-scalars]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/build-system/orchestration/src/compile/native_completion.rs#L108-L172
[console]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/atlas/evidence/checkpoints/public-console.json
[continuation-refusals]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/typing/src/lowerer.rs#L860-L870
[current]: https://github.com/CathedralOS/Omega/tree/aa8030676ef29dd7506dbb2111e4f1ae57e81004
[current-omega]: https://github.com/CathedralOS/Omega/tree/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline
[current-psi]: https://github.com/CathedralOS/Omega/tree/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline
[discovery]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/packages/package-compilation/src/source/source_imports/package_selection.rs#L313-L369
[encoding]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/06_native-encoding/src/lib.rs#L24-L55
[export-transport]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/native-compiler/src/realization/component_exports.rs#L285-L319
[factory]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/production/src/accepted.rs#L51-L91
[feedback]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/source_compilation.rs#L1333-L1385
[foreign-adapter]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/native-compiler/src/realization.rs#L155-L194
[generated-selection]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/source_compilation.rs#L1027-L1044
[grants]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/representations/native-effects/src/provider_grants.rs#L181-L238
[guard-materialization]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/04_physical-program-planning/src/instruction_selection/selection_interrupts.rs#L733-L745
[guard-opt]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/04_physical-program-planning/src/machine/optimization.rs#L205-L229
[guard-requirement]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/04_physical-program-planning/src/instruction_selection/selection_interrupts.rs#L124-L137
[guard-stack-check]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/04_physical-program-planning/src/instruction_selection/selection_interrupts.rs#L1160-L1183
[handler-loop]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/native-compiler/src/realization/callback_thunks.rs#L162-L205
[hosts]: https://github.com/CathedralOS/Omega/actions/runs/44227027634
[image-write]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/09_image-construction/native-artifact/src/package_publication.rs#L280-L319
[inputs-stage]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/00_compilation-inputs/src/lib.rs#L1-L3
[inspect-test]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/application/tests/named_psi_inspection.rs#L48-L75
[judge]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/checking/src/verdict.rs#L1554-L1585
[late-provisions]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/build-system/orchestration/src/compile/native_completion.rs#L170-L184
[late-psi]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/09_image-construction/native-artifact/src/native_artifact.rs#L173-L217
[layout]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/07_native-layout/src/lib.rs#L66-L128
[layout-data]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/representations/machine-code/src/code_layout.rs#L6-L24
[layout-reader]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/09_image-construction/image-emission/src/image.rs#L675-L701
[layout-writer]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/07_native-layout/function-layout/src/code_layout.rs#L75-L115
[ledger]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/pipeline-contracts.json
[lexer]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/lexing/lexer.rs#L64-L84
[lowering]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/lowering/src/compilation.rs#L19-L45
[merge]: https://github.com/CathedralOS/Omega/pull/4030
[native-caller]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/native-compiler/src/compile.rs#L91-L120
[native-plan]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/03_native-program-planning/src/body_planning.rs#L51-L77
[native-test-fixture]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/03_native-program-planning/src/abstract_optimization/verified_unit.rs#L592-L608
[object-side]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/native-compiler/src/pipeline.rs#L467-L507
[old-frame]: https://github.com/CathedralOS/Omega/blob/045a2345054bae0a1bad6ecd369675de4bae9fc3/omega-rust/omega/compilation/native-compiler/src/pipeline.rs#L201-L221
[old-omega]: https://github.com/CathedralOS/Omega/tree/045a2345054bae0a1bad6ecd369675de4bae9fc3/omega-rust/omega/compilation/pipeline
[old-psi]: https://github.com/CathedralOS/Omega/tree/045a2345054bae0a1bad6ecd369675de4bae9fc3/omega-rust/psi/compilation/pipeline
[parser]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/parsing/parser.rs#L57-L79
[physical]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/04_physical-program-planning/src/lib.rs#L120-L172
[portable-spec]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/wiki/spec/terminal-psi/product.md
[prep]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/preparation/src/driver.rs#L146-L173
[product-write]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/10_product-publication/src/lib.rs#L101-L128
[projection]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/02_portable-publication/src/provider_demand.rs#L1-L38
[pub-manifest]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/02_portable-publication/Cargo.toml#L7-L18
[published]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/02_portable-publication/src/lib.rs#L10-L83
[published-add]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/10_product-publication/src/output.rs#L301-L314
[resolved-tables]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/source_resolved/src/continuations.rs#L24-L65
[resolver]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/resolution/resolver.rs#L47-L108
[reuse-tests]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/tests/unit/reused_sources.rs#L39-L76
[runtime]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/interpreter/terminal-runtime/src/execution.rs#L263-L286
[scalar-eval]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/build-system/build-settings/src/activation/scalar_completion.rs#L95-L125
[self-call]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/source/psi/pipeline/03_symbol-resolved-trees-to-typed-trees/calls.omg#L156-L177
[self-psi]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/source/psi/README.md#L13-L23
[semantic-evidence]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/09_image-construction/native-artifact/src/physical/derivation/evidence.rs#L127-L152
[source-judge]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/source_checking.rs#L118-L163
[source-ops]: https://github.com/CathedralOS/Omega/tree/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations
[spill-materialization]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/04_physical-program-planning/src/allocation/runtime_spill_and_split.rs#L333-L345
[squash]: https://github.com/CathedralOS/Omega/actions/runs/44246232412/job/134605748977
[stream]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/source_parsing.rs#L91-L132
[supply]: https://github.com/CathedralOS/Omega/actions/runs/44241626718
[trust]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/verification/provider-correspondence/src/trust/admission_settlement.rs#L71-L91
[typed-feedback]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/typing/src/lowerer.rs#L812-L833
[typing]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/typing/src/lowerer.rs#L845-L874

[opt-order]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/wiki/spec/terminal-psi/product.md#L296-L330
[host-admission]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/wiki/spec/terminal-psi/product.md#L168-L193
[opt-refusal]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/source_publication.rs#L104-L119
[callback-walk]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/03_native-program-planning/src/callable_planning.rs#L199-L246
[psi-publish]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/source_publication.rs#L128-L161

[checked-owner]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/pipeline/01_source-compilation/src/operations/production/src/accepted.rs#L10-L21
[provider-reads]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/pipeline/02_portable-publication/src/provider_demand.rs#L41-L73
[closure-question]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/atlas/questions.md#L107-L137
[semantic-history]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/wiki/spec/terminal-psi/product.md#L46-L74

[boundary-checker]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/tools/xtask/src/boundary/linear_pipeline.rs

[line-installation]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/compilation/terminal-installation/src/lib.rs
[line-evaluation]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/psi/evaluation/artifact-evaluation/src/lib.rs
[line-build]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/compiler/build.rs
[line-package]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/packages/package-compilation/build.rs

[pilot-entry-reader]: https://github.com/CathedralOS/Omega/blob/aa8030676ef29dd7506dbb2111e4f1ae57e81004/omega-rust/omega/compilation/compiler/src/executable.rs#L23-L45
