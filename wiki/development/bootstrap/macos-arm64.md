# macOS ARM64 standalone native Gamma route

`bootstrap/gamma/compiler/macos_arm64/native.gamma` emits standalone macOS ARM64 Mach-O executables directly from the shared Gamma compiler (`compiler.gamma` + `frontend.gamma`), with no Alpha VM, host C/Rust compiler, or linker in generated programs.

Each emitted Mach-O image writes a 640-byte header with 11 fixed load commands (`__PAGEZERO`, `__TEXT`/`__text`, `__LINKEDIT`, `LC_DYLD_INFO_ONLY`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER /usr/lib/dyld`, deterministic zero `LC_UUID`, `LC_BUILD_VERSION` macOS 14.0, `LC_MAIN` with entry offset `0x1000` and an 8 MiB stack, and `LC_LOAD_DYLIB /usr/lib/libSystem.B.dylib`) padded to `0x1000`, followed by an 80-byte startup stub (`n_start`), the emitted ARM64 code, and zero padding to a 16 KiB page boundary. Emitted images carry zero dynamic imports and issue BSD syscalls (`SYS_mmap`, `SYS_read`, `SYS_write`, `SYS_exit`) directly through `svc #0x80`.

Runtime register and memory layout:
- `x19` points to 256 zero-initialized 64-bit Gamma virtual registers allocated on the Mach-O stack (`sub sp, sp, #2048`), so every register load or store is one 4-byte instruction.
- `x20` holds a 128 GiB private anonymous mapping from `mmap` (`MAP_PRIVATE | MAP_ANON`), exiting 3 on mapping or stdio error and retrying `EINTR` (4).
- `i_call` saves and restores `x30` on the 8 MiB stack around a uniform 4-byte `B` branch (`+-128 MiB` reach), supporting 131,072 recursive frames and O(1)-stack tail calls.
- Both `linux_x86_64/pairs/cumulative.gamma` (`macos`) and `linux_x86_64/pairs/live.gamma` (`macos-live`) work with the backend's generational pair collector.
- `i_limit` caps emitted code at `134,213,552` bytes (`(def i_limit () Int 134213553)`), keeping the 16 KiB-aligned image inside the 128 MiB buffered publication limit and returning exit 254 with no output on overflow.
- Because Apple Silicon requires a valid code signature to `exec` a Mach-O binary, the compiler emits deterministic unsigned `.macho` artifacts (used for byte-exact fixed-point comparison) and realization copies the artifact, sets executable permissions, and applies ad-hoc `codesign -f -s - -i gamma`.

## Cold construction and successor observations

Measured on macOS ARM64 (`Darwin` `arm64`, base `dbcf10a376b`, audited macOS ARM64 Alpha seed `alpha_arm64_macos` `a8a198082d00...`):

| Command | Observed result |
| --- | --- |
| `python3 tests/bootstrap/independent/source_test.py` | Cold `compiler0.macho` = `compiler1.macho` = `compiler2.macho` byte-exact (55,128 Gamma bytes `a42e9c450c28...` -> 147,456 Mach-O bytes `c25cf61e6626...`, cold build **10.541s**, peak child RSS 35,488 KiB); 40/40 differential semantic controls, 33/33 source rejections, 131,072 call-depth controls, 4/4 macOS boundary controls (exact/adjacent image capacity + closed stdin/stdout -> exit 3); native Alpha-compiler customer (43,933 Gamma bytes -> 131,072 Mach-O bytes `478067011ce3...`) emitted the byte-exact 211,137-byte Alpha compiler tape (`d494ba8914be...`), rebuilt identically on `alpha_arm64_macos`, and passed 40/40 + 33/33 controls |
| `python3 tests/bootstrap/independent/successor_test.py --reuse-constructed --literals` | Native Delta compiler (152,411 Gamma bytes -> 245,760 Mach-O bytes `14c810467014...` in **0.496s**; 3,082-byte receipt `bbd8d7fa...` in **0.005s**); byte-literals + Epsilon source encoder (7 positive, 10 malformed, 3 role/type refusals); native Epsilon evaluator reconstructed canonical 709,282-byte Gamma receipt (`f32f34b45b3f...`) in **3.358s** -> 1,327,104 Mach-O bytes (`3cb80256e61f...`) passing exit, stdin, trap, reject, and malformed-envelope controls (peak child RSS 53,728 KiB) |
| `macos-live` generational pair GC | Fixed point `live1.macho` = `live2.macho` byte-exact (147,456 bytes); 400,000-pair nursery-overflow churn program exited 0 with `b"*"` |
| Profile-2 compiled Omega bootstrap compiler (`omega-ocreq.macho`) | Compiled 1.8 MiB `omega_compiler.epsilon` + `main_ocreq.epsilon` -> 26 MiB Delta -> 35 MiB Gamma -> 58 MiB native ARM64 Mach-O executable; compiled OCREQ V1 `simple-42`, `simple-43`, and `with-helper` into Alpha tapes exiting 42, 43, and 42 on `alpha_arm64_macos`, and matched the interpreted native `epsilon` evaluator byte-for-byte (`0001000000`) on `tests/bootstrap/conformance/omega/program.omg` |

Note on `RLIMIT_AS` boundary testing: macOS rejects lowering `RLIMIT_AS` to 1 GiB inside `preexec_fn` because a forked Python process already maps more than 1 GiB of virtual address space for the dyld shared cache. `source_test.py` therefore runs the exact/adjacent image-capacity and closed stdin/stdout boundary checks on macOS (4 boundary controls, matching Windows).
