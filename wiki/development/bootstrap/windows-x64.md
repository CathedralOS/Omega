# Windows x64 bootstrap gate observations

The Alpha, Beta, Gamma, Delta, Epsilon, and `omega-*` bootstrap customer gates ran on Windows 11 Pro x64 through Git Bash from the audited Windows PE Alpha seed (`alpha_x64_windows.exe`) and the admitted Beta compiler tape, with no Wine layer, no Python semantic compiler, and no Rust semantic stage. Every portable and compiled-VM rung from Alpha through Omega `program.omg` (OCREQ V1) and `omega-controls` produced byte-exact artifacts and expected exit statuses on the native Windows host.

## Windows Alpha seed lazy-commit repair

The previous Windows PE seed (`e2556e507167…`) called `VirtualAlloc(NULL, 0x2000000000, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE)` at startup. Unlike Linux `mmap(..., MAP_NORESERVE)` and macOS `mmap`, Windows charges the entire 128 GiB `MEM_COMMIT` allocation against the system commit limit (RAM plus pagefile) before executing a single instruction. On this 128 GiB RAM desktop with an 8 GiB pagefile and ~65 GiB committed by active workloads (~71 GiB free commit), `VirtualAlloc` failed with `ERROR_COMMITMENT_LIMIT` (1455) and trapped at startup (`0xC000001D`, shell exit 132) even on a two-byte `halt` tape.

`bootstrap/alpha/alpha_x64_windows.hex` now reserves the 128 GiB extent with `VirtualAlloc(NULL, 0x2000000000, MEM_RESERVE, PAGE_NOACCESS)` (zero upfront commit charge) and installs a vectored exception handler (`AddVectoredExceptionHandler`) that demand-commits touched 1 MiB zeroed chunks:

- Read faults inside `[mem_base, mem_base + 0x2000000000)` use a two-slot `PAGE_READONLY` zero ring (2 MiB maximum commit across all 128 GiB, releasing the older slot via `VirtualFree(..., 0x100000, MEM_DECOMMIT)` and handling unaligned 8-byte reads across 1 MiB boundaries).
- Write faults remove any matching slot from the read-only ring and permanently commit the 1 MiB chunk as `PAGE_READWRITE`.
- Any `VirtualAlloc` or handler registration failure executes `ud2` (`0xC000001D`), preserving the audited startup/runtime Trap surface.

Re-forged through `cargo xtask alpha-forge`, the container stays 16,782,336 bytes with unchanged PE section layout and `.tape` hole at file offset `0x1400` (5,120), SHA-256 `4bf1f4ebc5d5daf4f4ad5636d8778650c88bc439940223f143e072f8d657fe60`.

## Host environment and prerequisites

All measurements below ran at base revision `4001493820e8772c02f558aed6f511c12cc94f0c` with the lazy-commit Windows Alpha seed and Git Bash portability fixes in this change.

| Component | Measured environment |
| --- | --- |
| Operating system | Microsoft Windows 11 Pro 10.0.26200 (64-bit, `MINGW64_NT-10.0-26200`) |
| CPU | 12th Gen Intel Core i9-12900K (16 cores, 24 logical processors) |
| Memory / pagefile | 127.8 GiB physical RAM (`134,004,600 KiB`), 8 GiB system-managed pagefile; ~71 GiB free commit at run start |
| Shell route | Git for Windows Bash (`& (Join-Path (git --exec-path) '../../../bin/bash.exe')`), GNU bash 4.4.23(1)-release (`x86_64-pc-msys`) |
| Host tools | Python 3.9.13 (Windows native `python3`), `sha256sum`, `dd`, `cmp`, built `target/debug/xtask.exe` (packing/forge/hygiene only) |
| Windows Alpha seed | `bootstrap/alpha/alpha_x64_windows.exe`, 16,782,336 bytes, SHA-256 `4bf1f4ebc5d5daf4f4ad5636d8778650c88bc439940223f143e072f8d657fe60` |

### Resource prerequisites on Windows x64

- **Commit charge:** With lazy commit, individual Alpha/Beta/Gamma/Delta/Epsilon runs commit only touched pages (for example, ~14–43 MiB for the Beta-written Gamma interpreter, ~65 MiB for 64 MiB Beta source bounds, ~134 MiB for `program.omg` OCREQ compilation on the Alpha-compiled Epsilon evaluator, and ~1.3 GiB for `--large-alpha`). A 128 GiB free commit limit is no longer required.
- **Disk space:** Temporary `build/` directories hold stamped 16 MiB PE containers per generated executable (~240 MiB for `build/source-gamma-reference`, ~50 MiB per `portable.py` directory, and ~50 MiB for `omega-executable`). Keep at least 1 GiB free when running multiple gates concurrently.
- **Git long paths:** `tests/bootstrap/interpreted/chain-hygiene.sh` initializes a temporary checkout under `%TEMP%`, which pushes nested `source-rust/` paths past Windows `MAX_PATH` (260 bytes) unless `core.longpaths true` is set on the fixture repository.
- **Native tools:** Git Bash provides POSIX `sh`, `dd`, `cmp`, `sha256sum`, and `cygpath`; Windows-native `python3` reads raw Win32 exit DWORDs (`tests/bootstrap/interpreted/alpha/native_exit.py`) and runs `tests/bootstrap/compiled.py` helpers.

## Gate observations

### Hygiene, source closures, and Alpha/Beta prerequisite

| Gate command (run via Git Bash) | Observed result |
| --- | --- |
| `sh tools/bootstrap/check-chain-hygiene.sh` | `rust producer omission: omitted (186 members, 724 steps, 0 findings)`; `bootstrap chain topology and path hygiene OK` |
| `sh tests/bootstrap/interpreted/chain-hygiene.sh` | Passed all archive, checkout, peer, flat-layout, gate-prefix, and Rust-producer omission cases |
| `cargo test -p xtask alpha_forge` / `source_closure` | `alpha_forge` 3/3 passed (including `windows_listing_reproduces_the_committed_seed`); `source_closure` 4/4 passed |
| `sh tests/bootstrap/interpreted/alpha-beta-edge.sh` | **VERIFIED:** forge provenance OK; PE/Mach-O/ELF container structure OK; `alpha conformance` 34/34 passed; `Alpha bounds (native)` 78/78 passed (including 128 GiB `ret-stack-*` and `call-stack-*`); Beta reconstruction byte-exact; root audit 12,536 -> 1,773 bytes; word-prefix 736/736 passed |
| `sh tests/bootstrap/interpreted/alpha/reference/diamond-py.sh` | Seed diamond 10/10 passed; reference bounds 72/72 passed |
| `sh tests/bootstrap/interpreted/beta/compiler/compiler-diamond.sh` | Compiler diamond 6/6 passed |
| `sh tests/bootstrap/interpreted/beta/compiler/register-address-regression.sh` | Passed (1,773-byte compiler, including 64 MiB source/output bounds) |

### Gamma and Delta customer gates

| Gate command (run via Git Bash) | Observed result |
| --- | --- |
| `python3 tests/bootstrap/conformance/check.py gamma build/win64-delta-gamma/reference` | `gamma: 69 passed, 0 failed` on the seed-reconstructed Beta-written Gamma evaluator |
| `python3 tests/bootstrap/interpreted/delta/interpreter.py build/win64-delta-gamma --host gamma` | 49/49 direct Delta interpreter observations passed on the Beta-written Gamma evaluator (102,210 Gamma bytes, SHA-256 `81cb5ba8610a…`) |
| `python3 tests/bootstrap/compiled_vm/source_test.py --large-alpha --compiler-only` | `compiler0 = compiler1 = compiler2` byte-exact (207,681-byte Alpha tape, SHA-256 `c3274d349b53…`, 34.890s); 40/40 differential controls, 33/33 rejections, call-depth (131,072 frames), and 5,030,606-byte packed large-Alpha tape (>16 MiB expanded, 3 guest outcomes + late refusal) passed |
| `python3 tests/bootstrap/interpreted/delta/interpreter.py build/win64-delta-alpha --host alpha --runner build/source-gamma-reference/compiler2 --epsilon` | Compiled to 342,133-byte Alpha tape (SHA-256 `e9136c37270b…`, 2.47s); 49/49 Delta observations, 5/5 Epsilon language observations, and 14/14 Epsilon syntax controls passed |
| `python3 tests/bootstrap/interpreted/delta/containment.py ... --host gamma --suite quick` / `--suite epsilon` (at `7686600ab67e2`) | 8/8 quick boundary controls passed (Profile 1 & 2 `source_bytes`, support custody space 5, exact `parse_depth` 1,024 compiled/executed and 1,025 `Incomplete 8`); actual 622,011-byte Epsilon sources compiled to exact bound 700,335-byte Gamma receipt (`b2e5836d46ba…`) and passed 19/19 Epsilon observations in 405.75s |
| `python3 tests/bootstrap/interpreted/delta/containment.py ... --host alpha --runner build/source-gamma-reference/compiler2 --suite boundaries` / `--suite compositions` / `--suite epsilon` (at `7686600ab67e2`) | 25/25 full resource boundaries (`source_bytes`, space 5 custody, `parse_depth`, `type_rows`, `constructor_rows`, `function_rows`, `active_env`, `syntax_storage`), 4/4 multi-axis compositions (100 KiB literal + 600-field wide match executed; 2,000 × 16 × 15 heavy-light executed; 6,000 × 125 × 15 -> `DCOUT 12` at 17,205,164 B; 4.19 MiB retired-arena corner -> `DCOUT 12` at 33,867,321 B), and 1/1 bound Epsilon receipt + 19/19 observations (55.75s) passed with zero raw status-252 failures |

### Epsilon customer gates

| Gate command (run via Git Bash) | Observed result |
| --- | --- |
| `python3 tests/bootstrap/interpreted/epsilon/portable.py build/win64-epsilon-cold` | Constructed canonical 700,335-byte Gamma receipt (SHA-256 `b2e5836d46ba4d5c7c745803ed10a368d26cdca5834a376c47a5c37faccb9d5a`) on the Beta-written Gamma evaluator in 345.984s; `language` 5/5 passed |
| `python3 tests/bootstrap/interpreted/epsilon/portable.py build/win64-epsilon-syntax --receipt build/win64-epsilon-cold/evaluator.gamma --profile syntax-controls` | `syntax-controls` 14/14 passed |
| `python3 tests/bootstrap/interpreted/epsilon/portable.py build/win64-epsilon-envelope --receipt build/win64-epsilon-cold/evaluator.gamma --profile envelope` | `envelope` 49/49 passed |
| `python3 tests/bootstrap/interpreted/epsilon/portable.py build/win64-epsilon-historical --receipt build/win64-epsilon-cold/evaluator.gamma --profile historical-at` | `historical-at` 2/5 passed; the 3 `@` cases returned `02 02 a7 00 00 00` (invalid token at source byte 167), matching Linux x86-64 byte for byte |
| `python3 tests/bootstrap/conformance/check.py epsilon [--profile input-view\|syntax-controls] build/source-gamma-reference/epsilon build/source-gamma-reference/epsilon.delta` | `language` 5/5, `input-view` 6/6, `syntax-controls` 14/14 passed on the Alpha-compiled Epsilon evaluator |
| `python3 tests/bootstrap/interpreted/epsilon/console_output.py build/source-gamma-reference/epsilon.delta build/win64-delta-alpha/interpreter.vm` | `Console output observations passed` |

### `omega-*` customer gates

| Gate / route (run via Git Bash) | Observed result |
| --- | --- |
| `sh tests/bootstrap/interpreted/omega-executable/run.sh --identity` | `Omega executable: identity legs green; execution legs need a seed host` |
| `sh tests/bootstrap/interpreted/omega-executable/run.sh` (Beta-written Gamma interpreter, 256 live call contexts) | Beta/Gamma reconstruction byte-exact; reconstructed the bound 692,938-byte Epsilon execution receipt (`cc781abb4ea5bfd276afd316223215bf4b0054ee4ed7b825a85c6fc213b1fb90`) in 343.688s (status 0); evaluating the 1,217,225-byte `omega_compiler.epsilon` + `main_ocreq.epsilon` customer on the 381-byte canonical OCREQ V1 `program.omg` request exited with evaluator status **250** (`StackExhausted`, empty stdout/stderr) after 1,800.922s |
| `python3 tests/bootstrap/compiled_vm/source_test.py --omega` (seed-built Gamma-to-Alpha compiler, 131,072 Gamma frames, same Windows x64 Alpha seed) | Rebuilt `compiler0 = compiler1 = compiler2` (30.046s), passed 40+33 Gamma controls, Delta customer (152,411 -> 491,064 Alpha bytes `c98cbbd5…` in 5.188s; 3,082-byte receipt `bbd8d7fa…` in 0.078s matching Gamma interpreter), Epsilon customer (identical 700,335-byte receipt `b2e5836d…` in 21.437s -> 2,181,525 Alpha bytes `19227a38…`), and compiled the exact same 1,217,225-byte `omega_compiler.epsilon` + `main_ocreq.epsilon` customer on OCREQ V1 `program.omg` into a 50-byte Alpha tape (`7f22a6c26b9c2876da3ccba9c62fe1cc071cde61fb31399b0d35fb1fa7ca9cae`) in 303.969s, stamped into `alpha_x64_windows.exe` and executed to **exit 42** |
| `python3 tests/bootstrap/conformance/check.py omega ...` (driving the seed-built Alpha Epsilon evaluator on `program.omg`) | `omega: 1 passed, 0 failed` (exit 42, empty stdout/stderr) |
| `omega-controls` (`controls_b.epsilon`, 1,200,986 Epsilon bytes on seed-built Alpha Epsilon evaluator) | Emitted exact 22-byte Alpha tape -> **exit 42** in 338.766s |

### Recorded limit

The status-250 exit in `tests/bootstrap/interpreted/omega-executable/run.sh` is the Beta-written Gamma interpreter's fixed 256-context / stack boundary (`bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md`) reached by the current 1,198,182-byte `omega_compiler.epsilon` closure, not a Windows-host defect. The same 1,217,225-byte customer and 381-byte OCREQ V1 request compile and run to exit 42 on the same Windows x64 Alpha seed when Gamma runs through the seed-built Alpha backend (131,072 frames).

## Standalone native Windows x64 PE32+ Gamma route

`bootstrap/gamma/compiler/windows_x86_64/native.gamma` emits standalone Windows x64 PE32+ console executables directly from the shared Gamma compiler (`compiler.gamma` + `frontend.gamma`), with no Alpha VM, Wine, host C/Rust compiler, or linker in generated programs. Each emitted PE32+ image imports only eight `KERNEL32.dll` routines (`GetStdHandle`, `ReadFile`, `WriteFile`, `GetLastError`, `VirtualAlloc`, `VirtualFree`, `AddVectoredExceptionHandler`, `ExitProcess`), reserves a 128 GiB arena with the same 1 MiB demand-committing VEH handler as `alpha_x64_windows.hex` (2-slot `PAGE_READONLY` zero ring on reads, permanent `PAGE_READWRITE` commit on writes, exit 3 on commit or I/O error), uses the shared 8 MiB young-gen copying pair collector and 4 KiB buffered stdio, reserves a 4 MiB PE stack for 131,072 Gamma call frames, and enforces a 128 MiB emitted-image cap (`i_limit` = 134,215,857 code bytes, returning exit 254 with no output on overflow).

Cold construction starts from the audited Windows Alpha seed (`alpha_x64_windows.exe`), the admitted Beta tape, and the Beta-written Gamma evaluator (`41705ff6d8711` base plus `windows_x86_64/native.gamma` on the same Windows 11 Pro x64 host above):

| Gate command (run via Git Bash / PowerShell) | Observed result |
| --- | --- |
| `python3 tests/bootstrap/independent/source_test.py` | Cold `compiler0.exe` = `compiler1.exe` = `compiler2.exe` byte-exact (56,512 Gamma bytes `585ce07da089…` -> 278,016 PE bytes `7e2c7d8acd24…`, cold build 112.125s); 40/40 differential semantic controls, 33/33 source rejections, 131,072 call-depth controls, 4/4 Windows boundary controls (exact/adjacent image capacity + invalid stdin/stdout handles -> exit 3); native Alpha-compiler customer (43,315 Gamma bytes -> 246,272 PE bytes `b43d359fed97…`) emitted the byte-exact 207,681-byte Alpha compiler tape (`c3274d349b53…`), rebuilt identically on the Alpha seed, and passed 40/40 + 33/33 controls |
| `python3 tests/bootstrap/independent/successor_test.py --reuse-constructed --literals --compile-epsilon --omega` | Native Delta compiler (152,411 Gamma bytes -> 508,928 PE bytes `2821e086e955…` in 0.688s; 3,082-byte receipt `bbd8d7fa…` in 0.219s matching Gamma evaluator); byte-literals + Epsilon source encoder (7 positive, 10 malformed, 3 role/type refusals); native Epsilon evaluator reconstructed canonical 700,335-byte Gamma receipt (`b2e5836d46ba…`) in 2.688s -> 1,931,776 PE bytes (`b8203e1281ce…`); native Epsilon-to-Delta compiler (650,640 Delta bytes -> 3,244,032 PE bytes `50f69b584a9b…`) passed all lexical, 20 scalar, 3 refusal, enum (+ Alpha tape), request/UTF-8, 300,000-transfer storage, digits, console-lines (+ Alpha tape), compiler-signature (+ Alpha tape), 17-case string scanner (+ Alpha tape), and 23-case public lexer (+ Alpha tape, 465-byte observation `7d7a561d217e…`) checks; native Epsilon evaluator compiled 1,217,225-byte `omega_compiler.epsilon` + `main_ocreq.epsilon` on OCREQ V1 `program.omg` into the exact 50-byte Alpha tape (`7f22a6c26b9c…`) -> **exit 42** in **46.719s** |
| `python3 tests/bootstrap/independent/epsilon/payload_sums_test.py --host build/win-host` | 6/6 passed (`positive-all`, `trap-second-arg`, `trap-middle-arg`, 2 negative twins, pure-mode unsupported control) matching the native Windows Epsilon evaluator byte-for-byte |
| `python3 tests/bootstrap/independent/epsilon/indexed_receivers_test.py --host build/win-host` | 7/7 passed (`positive-all`, 4 `IndexRange`/`ByteRange` trap-ordering cases, 2 negative receiver twins) matching the native Windows Epsilon evaluator byte-for-byte |
| `python3 tests/bootstrap/independent/successor_test.py --reuse-constructed --compile-epsilon --compile-omega` | On rebased `4cf4b67f39749` (post-#7819 `machine`-only closure, 1,264,976 Epsilon bytes `f9a3279d92f9…`), compiled through Profile-2 native Epsilon-to-Delta (`3,354,624` PE bytes `463c26529442…`) -> `18,508,462` linked Delta bytes (`2312cc67c5b1…`, 3,944 `def`s, 29.078s) -> `26,141,933` Gamma bytes (`e62dbcbf6982…`, 41.094s) -> `58,216,448` standalone Windows PE32+ bytes (`5be36e64b04b…`, 49.938s; total 120.110s). Executed on canonical OCREQ V1 `program.omg` in **1.922s** (byte-exact 50-byte Alpha tape `7f22a6c26b9c…` -> **exit 42**, 24.3× faster than the 46.719s pre-#7819 native Epsilon evaluator and 158.2× faster than the 303.969s Alpha VM evaluator), plus 7/7 positive/negative controls (`return-43` -> exit 43 in 0.578s; `empty`, `truncated-header`, `bad-magic`, `trailing-byte`, `bad-program-type`, `syntax-error` refusals with no partial tape publication) and all `--compile-epsilon` controls |

### Compiled Omega lowering comparison on Windows x64

Lowering total receiver/local field chains directly through `epsilon_compiled_place_field` + `epsilon_compiled_read`, writing total non-view places directly via `epsilon_compiled_write_place` without a redundant pre-read, forwarding total scalar literals directly in stored arguments/assignments/`let`/indexes/slices/transitions, and inlining up to six statements per stored block chunk (eliminating per-statement `ep_block_*` and zero-statement `ep_block_end_*` wrapper functions) reduced both emitted size and runtime on the same 1,217,225-byte `omega_compiler.epsilon` + `main_ocreq.epsilon` input (`ff2563aefbdb2` base, same Windows 11 Pro x64 host):

| Measurement (1,217,225-byte Omega OCREQ closure) | Baseline lowering (`ff2563aefbdb2`) | Revised lowering | Change |
| --- | ---: | ---: | ---: |
| Linked Delta source bytes | 24,374,903 | 17,667,157 | −27.5% |
| Top-level Delta `def`s (`function_rows` limit 32,768) | 10,651 | 3,823 | −64.1% |
| Emitted Gamma bytes | 35,760,834 | 24,985,308 | −30.1% |
| Standalone Windows PE32+ bytes (`i_limit` 128 MiB) | 74,958,336 | 55,604,224 | −25.8% |
| End-to-end compile time (Epsilon + Delta P2 + Gamma PE32+) | 354.749s | 128.860s | 2.75× faster |
| `omega-ocreq.exe` on `program.omg` (50-byte Alpha tape -> exit 42) | 6.266s | 2.313s | 2.71× faster (20.2× vs evaluator, 131.4× vs Alpha VM) |

Trust boundary: the compiled `omega-ocreq.exe` executable is constructed entirely from the audited Windows Alpha seed (`alpha_x64_windows.exe`), the admitted Beta tape, the Beta-written Gamma evaluator, and repository-owned Gamma/Delta/Epsilon sources; Python and `xtask` only pack declared manifests, frame DCREQ headers, stamp emitted Alpha tapes, and check observations.
