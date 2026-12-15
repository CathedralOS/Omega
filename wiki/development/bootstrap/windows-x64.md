# Windows x64 bootstrap gate observations

The Alpha, Beta, Gamma, Delta, Epsilon, and `omega-*` bootstrap tests ran on Windows 11 Pro x64 under Git Bash from the audited Windows PE Alpha seed (`alpha_x64_windows.exe`) and trusted Beta compiler tape—without Wine, a Python semantic compiler, or any Rust compiler stage. Every portable and compiled-VM stage from Alpha through Omega `program.omg` (OCREQ V1) and `omega-controls` produced byte-exact outputs and expected exit codes natively on Windows.

## Windows Alpha seed lazy-commit repair

The earlier Windows PE seed (`e2556e507167…`) called `VirtualAlloc(NULL, 0x2000000000, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE)` at startup. Unlike Linux `mmap(..., MAP_NORESERVE)` and macOS `mmap`, Windows charges the full 128 GiB `MEM_COMMIT` upfront against the system commit limit (RAM plus pagefile) before running a single instruction. On this 128 GiB desktop with an 8 GiB pagefile and ~65 GiB already committed (~71 GiB free), `VirtualAlloc` failed with `ERROR_COMMITMENT_LIMIT` (1455) and trapped at startup (`0xC000001D`, shell exit 132) even for a two-byte `halt` tape.

`bootstrap/alpha/alpha_x64_windows.hex` now reserves the 128 GiB region with `VirtualAlloc(NULL, 0x2000000000, MEM_RESERVE, PAGE_NOACCESS)` (zero upfront commit) and installs a vectored exception handler (`AddVectoredExceptionHandler`) that commits touched 1 MiB zeroed chunks on demand:

- Read faults inside `[mem_base, mem_base + 0x2000000000)` use a two-slot `PAGE_READONLY` zero ring (at most 2 MiB committed across all 128 GiB, releasing the older slot with `VirtualFree(..., 0x100000, MEM_DECOMMIT)` and supporting unaligned 8-byte reads across 1 MiB boundaries).
- Write faults evict any matching slot from the read-only ring and permanently commit that 1 MiB chunk as `PAGE_READWRITE`.
- Any `VirtualAlloc` or handler-registration failure executes `ud2` (`0xC000001D`), keeping the expected startup and runtime trap behavior.

Rebuilt with `cargo xtask alpha-forge`, the container stays 16,782,336 bytes with the same PE section layout and `.tape` hole at file offset `0x1400` (5,120), SHA-256 `4bf1f4ebc5d5daf4f4ad5636d8778650c88bc439940223f143e072f8d657fe60`.

## Host environment and prerequisites

All measurements below ran on base revision `4001493820e8772c02f558aed6f511c12cc94f0c` with the lazy-commit Windows Alpha seed and Git Bash fixes in this change.

| Component | Measured environment |
| --- | --- |
| Operating system | Microsoft Windows 11 Pro 10.0.26200 (64-bit, `MINGW64_NT-10.0-26200`) |
| CPU | 12th Gen Intel Core i9-12900K (16 cores, 24 logical processors) |
| Memory / pagefile | 127.8 GiB physical RAM (`134,004,600 KiB`), 8 GiB system-managed pagefile; ~71 GiB free commit at run start |
| Shell route | Git for Windows Bash (`& (Join-Path (git --exec-path) '../../../bin/bash.exe')`), GNU bash 4.4.23(1)-release (`x86_64-pc-msys`) |
| Host tools | Python 3.9.13 (Windows native `python3`), `sha256sum`, `dd`, `cmp`, built `target/debug/xtask.exe` (packing/forge/hygiene only) |
| Windows Alpha seed | `bootstrap/alpha/alpha_x64_windows.exe`, 16,782,336 bytes, SHA-256 `4bf1f4ebc5d5daf4f4ad5636d8778650c88bc439940223f143e072f8d657fe60` |

### Resource prerequisites on Windows x64

- **Commit charge:** Lazy commit charges only touched pages (~14–43 MiB for the Beta-written Gamma interpreter, ~65 MiB for 64 MiB Beta source limits, ~134 MiB for `program.omg` OCREQ compilation on the Alpha-compiled Epsilon evaluator, and ~1.3 GiB for `--large-alpha`). A 128 GiB free commit limit is no longer needed.
- **Disk space:** Temporary `build/` folders store stamped 16 MiB PE containers per generated executable (~240 MiB for `build/source-gamma-reference`, ~50 MiB per `portable.py` directory, and ~50 MiB for `omega-executable`). Keep at least 1 GiB free when running multiple suites concurrently.
- **Git long paths:** `tests/bootstrap/interpreted/chain-hygiene.sh` creates a temporary checkout under `%TEMP%`, which pushes nested `source-rust/` paths past Windows `MAX_PATH` (260 bytes) unless `core.longpaths true` is set on the fixture repo.
- **Native tools:** Git Bash supplies POSIX `sh`, `dd`, `cmp`, `sha256sum`, and `cygpath`; Windows-native `python3` reads raw Win32 exit DWORDs (`tests/bootstrap/interpreted/alpha/native_exit.py`) and runs `tests/bootstrap/compiled.py` helpers.

## Gate observations

### Hygiene, source closures, and Alpha/Beta prerequisite

| Gate command (run via Git Bash) | Observed result |
| --- | --- |
| `sh tools/bootstrap/check-chain-hygiene.sh` | `rust producer omission: omitted (186 members, 724 steps, 0 findings)`; `bootstrap chain topology and path hygiene OK` |
| `sh tests/bootstrap/interpreted/chain-hygiene.sh` | Passed all archive, checkout, peer, flat-layout, gate-prefix, and Rust-producer omission cases |
| `cargo test -p xtask alpha_forge` / `source_closure` | `alpha_forge` 3/3 passed (including `windows_listing_reproduces_the_committed_seed`); `source_closure` 4/4 passed |
| `sh tests/bootstrap/interpreted/alpha-beta-edge.sh` | **VERIFIED:** forge source check OK; PE/Mach-O/ELF container layout OK; `alpha conformance` 34/34 passed; `Alpha bounds (native)` 78/78 passed (including 128 GiB `ret-stack-*` and `call-stack-*`); Beta rebuild byte-exact; root audit 12,536 -> 1,773 bytes; word-prefix 736/736 passed |
| `sh tests/bootstrap/interpreted/alpha/reference/diamond-py.sh` | Seed diamond 10/10 passed; reference bounds 72/72 passed |
| `sh tests/bootstrap/interpreted/beta/compiler/compiler-diamond.sh` | Compiler diamond 6/6 passed |
| `sh tests/bootstrap/interpreted/beta/compiler/register-address-regression.sh` | Passed (1,773-byte compiler, including 64 MiB source/output bounds) |

### Gamma and Delta customer gates

| Gate command (run via Git Bash) | Observed result |
| --- | --- |
| `python3 tests/bootstrap/conformance/check.py gamma build/win64-delta-gamma/reference` | `gamma: 69 passed, 0 failed` on the seed-rebuilt Beta-written Gamma evaluator |
| `python3 tests/bootstrap/interpreted/delta/interpreter.py build/win64-delta-gamma --host gamma` | 49/49 direct Delta interpreter tests passed on the Beta-written Gamma evaluator (102,210 Gamma bytes, SHA-256 `81cb5ba8610a…`) |
| `python3 tests/bootstrap/compiled_vm/source_test.py --large-alpha --compiler-only` | `compiler0 = compiler1 = compiler2` byte-exact (207,681-byte Alpha tape, SHA-256 `c3274d349b53…`, 34.890s); 40/40 differential tests, 33/33 rejections, call-depth (131,072 frames), and 5,030,606-byte packed large-Alpha tape (>16 MiB expanded, 3 guest outcomes + late refusal) passed |
| `python3 tests/bootstrap/interpreted/delta/interpreter.py build/win64-delta-alpha --host alpha --runner build/source-gamma-reference/compiler2 --epsilon` | Compiled to 342,133-byte Alpha tape (SHA-256 `e9136c37270b…`, 2.47s); 49/49 Delta tests, 5/5 Epsilon language tests, and 14/14 Epsilon syntax tests passed |
| `python3 tests/bootstrap/interpreted/delta/containment.py ... --host gamma --suite quick` / `--suite epsilon` (at `7686600ab67e2`) | 8/8 quick boundary tests passed (Profile 1 & 2 `source_bytes`, support-ownership space 5, exact `parse_depth` 1,024 compiled/executed and 1,025 `Incomplete 8`); 622,011-byte Epsilon source compiled to the exact pinned 700,335-byte Gamma output (`b2e5836d46ba…`) and passed 19/19 Epsilon tests in 405.75s |
| `python3 tests/bootstrap/interpreted/delta/containment.py ... --host alpha --runner build/source-gamma-reference/compiler2 --suite boundaries` / `--suite compositions` / `--suite epsilon` (at `7686600ab67e2`) | 25/25 resource boundaries (`source_bytes`, space 5 ownership, `parse_depth`, `type_rows`, `constructor_rows`, `function_rows`, `active_env`, `syntax_storage`), 4/4 combined cases (100 KiB literal + 600-field wide match ran; 2,000 × 16 × 15 heavy-light ran; 6,000 × 125 × 15 -> `DCOUT 12` at 17,205,164 B; 4.19 MiB retired-arena corner -> `DCOUT 12` at 33,867,321 B), and 1/1 pinned Epsilon output + 19/19 tests (55.75s) passed with zero raw status-252 failures |

### Epsilon customer gates

| Gate command (run via Git Bash) | Observed result |
| --- | --- |
| `python3 tests/bootstrap/interpreted/epsilon/portable.py build/win64-epsilon-cold` | Built canonical 700,335-byte Gamma output (SHA-256 `b2e5836d46ba4d5c7c745803ed10a368d26cdca5834a376c47a5c37faccb9d5a`) on the Beta-written Gamma evaluator in 345.984s; `language` 5/5 passed |
| `python3 tests/bootstrap/interpreted/epsilon/portable.py build/win64-epsilon-syntax --receipt build/win64-epsilon-cold/evaluator.gamma --profile syntax-controls` | `syntax-controls` 14/14 passed |
| `python3 tests/bootstrap/interpreted/epsilon/portable.py build/win64-epsilon-envelope --receipt build/win64-epsilon-cold/evaluator.gamma --profile envelope` | `envelope` 49/49 passed |
| `python3 tests/bootstrap/interpreted/epsilon/portable.py build/win64-epsilon-historical --receipt build/win64-epsilon-cold/evaluator.gamma --profile historical-at` | `historical-at` 2/5 passed; the 3 `@` cases returned `02 02 a7 00 00 00` (invalid token at source byte 167), matching Linux x86-64 byte for byte |
| `python3 tests/bootstrap/conformance/check.py epsilon [--profile input-view\|syntax-controls] build/source-gamma-reference/epsilon build/source-gamma-reference/epsilon.delta` | `language` 5/5, `input-view` 6/6, `syntax-controls` 14/14 passed on the Alpha-compiled Epsilon evaluator |
| `python3 tests/bootstrap/interpreted/epsilon/console_output.py build/source-gamma-reference/epsilon.delta build/win64-delta-alpha/interpreter.vm` | `Console output observations passed` |

### `omega-*` customer gates

| Gate / route (run via Git Bash) | Observed result |
| --- | --- |
| `sh tests/bootstrap/interpreted/omega-executable/run.sh --identity` | `Omega executable: identity legs green; execution legs need a seed host` |
| `sh tests/bootstrap/interpreted/omega-executable/run.sh` (Beta-written Gamma interpreter, 256 live call contexts) | Beta and Gamma rebuilds byte-exact; rebuilt the pinned 692,938-byte Epsilon execution output (`cc781abb4ea5bfd276afd316223215bf4b0054ee4ed7b825a85c6fc213b1fb90`) in 343.688s (status 0); running the 1,217,225-byte `omega_compiler.epsilon` + `main_ocreq.epsilon` bundle on the 381-byte canonical OCREQ V1 `program.omg` request exited with evaluator status **250** (`StackExhausted`, empty stdout/stderr) after 1,800.922s |
| `python3 tests/bootstrap/compiled_vm/source_test.py --omega` (seed-built Gamma-to-Alpha compiler, 131,072 Gamma frames, same Windows x64 Alpha seed) | Rebuilt `compiler0 = compiler1 = compiler2` (30.046s), passed 40+33 Gamma tests, Delta test (152,411 -> 491,064 Alpha bytes `c98cbbd5…` in 5.188s; 3,082-byte output `bbd8d7fa…` in 0.078s matching Gamma interpreter), Epsilon test (identical 700,335-byte output `b2e5836d…` in 21.437s -> 2,181,525 Alpha bytes `19227a38…`), and compiled the same 1,217,225-byte `omega_compiler.epsilon` + `main_ocreq.epsilon` bundle on OCREQ V1 `program.omg` to a 50-byte Alpha tape (`7f22a6c26b9c2876da3ccba9c62fe1cc071cde61fb31399b0d35fb1fa7ca9cae`) in 303.969s, stamped into `alpha_x64_windows.exe` and executed to **exit 42** |
| `python3 tests/bootstrap/conformance/check.py omega ...` (running the seed-built Alpha Epsilon evaluator on `program.omg`) | `omega: 1 passed, 0 failed` (exit 42, empty stdout/stderr) |
| `omega-controls` (`controls_b.epsilon`, 1,200,986 Epsilon bytes on seed-built Alpha Epsilon evaluator) | Emitted exact 22-byte Alpha tape -> **exit 42** in 338.766s |

### Recorded limit

The status-250 exit in `tests/bootstrap/interpreted/omega-executable/run.sh` comes from the Beta-written Gamma interpreter's fixed 256-context stack limit (`bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md`), which the 1,198,182-byte `omega_compiler.epsilon` bundle exceeds—not from a Windows host bug. The same 1,217,225-byte compiler and 381-byte OCREQ V1 request compile and exit 42 on the same Windows x64 Alpha seed when Gamma runs through the seed-built Alpha backend (131,072 frames).

## Standalone native Windows x64 PE32+ Gamma route

`bootstrap/gamma/compiler/windows_x86_64/native.gamma` emits standalone Windows x64 PE32+ console executables directly from the shared Gamma compiler (`compiler.gamma` + `frontend.gamma`), with no Alpha VM, Wine, C/Rust compiler, or linker in the output. Each PE32+ binary imports only eight `KERNEL32.dll` functions (`GetStdHandle`, `ReadFile`, `WriteFile`, `GetLastError`, `VirtualAlloc`, `VirtualFree`, `AddVectoredExceptionHandler`, `ExitProcess`). It reserves a 128 GiB arena using the same 1 MiB lazy-commit VEH handler as `alpha_x64_windows.hex` (two-slot `PAGE_READONLY` zero ring on reads, permanent `PAGE_READWRITE` commit on writes, exit 3 on commit or I/O failure), uses the shared 8 MiB nursery copying pair collector and 4 KiB buffered stdio, reserves a 4 MiB PE stack for 131,072 Gamma frames, and caps emitted code at 128 MiB (`i_limit` = 134,215,857 code bytes, exiting 254 with no output on overflow).

Cold builds start from the audited Windows Alpha seed (`alpha_x64_windows.exe`), the trusted Beta tape, and the Beta-written Gamma evaluator (`41705ff6d8711` base plus `windows_x86_64/native.gamma` on the same Windows 11 Pro x64 host):

| Gate command (run via Git Bash / PowerShell) | Observed result |
| --- | --- |
| `python3 tests/bootstrap/independent/native/source_test.py` | Cold `compiler0.exe` = `compiler1.exe` = `compiler2.exe` byte-exact (56,512 Gamma bytes `585ce07da089…` -> 278,016 PE bytes `7e2c7d8acd24…`, cold build 112.125s); 40/40 differential tests, 33/33 source rejections, 131,072 call-depth checks, 4/4 Windows boundary tests (exact/adjacent image capacity + invalid stdin/stdout handles -> exit 3); native Alpha-compiler build (43,315 Gamma bytes -> 246,272 PE bytes `b43d359fed97…`) emitted the byte-exact 207,681-byte Alpha compiler tape (`c3274d349b53…`), rebuilt identically on the Alpha seed, and passed 40/40 + 33/33 checks |
| `python3 tests/bootstrap/independent/native/successor_test.py --reuse-constructed --literals --compile-epsilon --omega` | Native Delta compiler (152,411 Gamma bytes -> 508,928 PE bytes `2821e086e955…` in 0.688s; 3,082-byte output `bbd8d7fa…` in 0.219s matching Gamma evaluator); byte-literals + Epsilon source encoder (7 positive, 10 malformed, 3 role/type refusals); native Epsilon evaluator rebuilt canonical 700,335-byte Gamma output (`b2e5836d46ba…`) in 2.688s -> 1,931,776 PE bytes (`b8203e1281ce…`); native Epsilon-to-Delta compiler (650,640 Delta bytes -> 3,244,032 PE bytes `50f69b584a9b…`) passed all lexical, 20 scalar, 3 refusal, enum (+ Alpha tape), request/UTF-8, 300,000-transfer storage, digits, console-lines (+ Alpha tape), compiler-signature (+ Alpha tape), 17-case string scanner (+ Alpha tape), and 23-case public lexer (+ Alpha tape, 465-byte output `7d7a561d217e…`) checks; native Epsilon evaluator compiled 1,217,225-byte `omega_compiler.epsilon` + `main_ocreq.epsilon` on OCREQ V1 `program.omg` to the exact 50-byte Alpha tape (`7f22a6c26b9c…`) -> **exit 42** in **46.719s** |
| `python3 tests/bootstrap/independent/epsilon/payload_sums_test.py --host build/win-host` | 6/6 passed (`positive-all`, `trap-second-arg`, `trap-middle-arg`, 2 negative twins, pure-mode unsupported test), matching the native Windows Epsilon evaluator byte for byte |
| `python3 tests/bootstrap/independent/epsilon/indexed_receivers_test.py --host build/win-host` | 7/7 passed (`positive-all`, 4 `IndexRange`/`ByteRange` trap-ordering cases, 2 negative receiver twins), matching the native Windows Epsilon evaluator byte for byte |
| `python3 tests/bootstrap/independent/native/successor_test.py --reuse-constructed --compile-epsilon --compile-omega` | On rebased `4cf4b67f39749` (post-#7819 `machine`-only bundle, 1,264,976 Epsilon bytes `f9a3279d92f9…`), compiled through Profile-2 native Epsilon-to-Delta (`3,354,624` PE bytes `463c26529442…`) -> `18,508,462` linked Delta bytes (`2312cc67c5b1…`, 3,944 `def`s, 29.078s) -> `26,141,933` Gamma bytes (`e62dbcbf6982…`, 41.094s) -> `58,216,448` standalone Windows PE32+ bytes (`5be36e64b04b…`, 49.938s; total 120.110s). Ran canonical OCREQ V1 `program.omg` in **1.922s** (byte-exact 50-byte Alpha tape `7f22a6c26b9c…` -> **exit 42**, 24.3× faster than the 46.719s pre-#7819 native Epsilon evaluator and 158.2× faster than the 303.969s Alpha VM evaluator), plus 7/7 positive/negative tests (`return-43` -> exit 43 in 0.578s; `empty`, `truncated-header`, `bad-magic`, `trailing-byte`, `bad-program-type`, `syntax-error` refusals with no partial tape output) and all `--compile-epsilon` checks |

### Compiled Omega lowering comparison on Windows x64

Four lowering changes cut both generated size and runtime on the same 1,217,225-byte `omega_compiler.epsilon` + `main_ocreq.epsilon` input (`ff2563aefbdb2` base, same Windows 11 Pro x64 host): lowering total receiver/local field chains directly with `epsilon_compiled_place_field` + `epsilon_compiled_read`; writing total non-view places directly with `epsilon_compiled_write_place` without a redundant pre-read; forwarding total scalar literals directly in stored arguments, assignments, `let`, indexes, slices, and transitions; and inlining up to six statements per stored block chunk (removing per-statement `ep_block_*` and empty `ep_block_end_*` wrappers).

| Measurement (1,217,225-byte Omega OCREQ closure) | Baseline lowering (`ff2563aefbdb2`) | Revised lowering | Change |
| --- | ---: | ---: | ---: |
| Linked Delta source bytes | 24,374,903 | 17,667,157 | −27.5% |
| Top-level Delta `def`s (`function_rows` limit 32,768) | 10,651 | 3,823 | −64.1% |
| Emitted Gamma bytes | 35,760,834 | 24,985,308 | −30.1% |
| Standalone Windows PE32+ bytes (`i_limit` 128 MiB) | 74,958,336 | 55,604,224 | −25.8% |
| End-to-end compile time (Epsilon + Delta P2 + Gamma PE32+) | 354.749s | 128.860s | 2.75× faster |
| `omega-ocreq.exe` on `program.omg` (50-byte Alpha tape -> exit 42) | 6.266s | 2.313s | 2.71× faster (20.2× vs evaluator, 131.4× vs Alpha VM) |

Trust boundary: `omega-ocreq.exe` is built solely from the audited Windows Alpha seed (`alpha_x64_windows.exe`), the trusted Beta tape, the Beta-written Gamma evaluator, and repository Gamma/Delta/Epsilon sources. Python and `xtask` only pack manifests, frame DCREQ headers, stamp Alpha tapes, and check results.
