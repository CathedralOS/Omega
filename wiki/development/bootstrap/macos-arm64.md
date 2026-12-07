# macOS ARM64 standalone native Gamma route

`bootstrap/gamma/compiler/macos_arm64/native.gamma` emits standalone macOS ARM64 Mach-O executables directly from the shared Gamma compiler (`compiler.gamma` + `frontend.gamma`), with no Alpha VM, host C/Rust compiler, or linker in generated programs.

Each emitted Mach-O image writes a 640-byte header with 11 fixed load commands (`__PAGEZERO`, `__TEXT`/`__text`, `__LINKEDIT`, `LC_DYLD_INFO_ONLY`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER /usr/lib/dyld`, deterministic zero `LC_UUID`, `LC_BUILD_VERSION` macOS 14.0, `LC_MAIN` with entry offset `0x1000` and an 8 MiB stack, and `LC_LOAD_DYLIB /usr/lib/libSystem.B.dylib`) padded to `0x1000`, followed by an 80-byte startup stub (`n_start`), the emitted ARM64 code, and zero padding to a 16 KiB page boundary. Emitted images carry zero dynamic imports and issue BSD syscalls (`SYS_mmap`, `SYS_read`, `SYS_write`, `SYS_exit`) directly through `svc #0x80`.

Runtime register and memory layout:
- `x19` points to 256 zero-initialized 64-bit Gamma virtual registers allocated on the Mach-O stack (`sub sp, sp, #2048`), so every register load or store is one 4-byte instruction.
- `x20` holds a 128 GiB private anonymous mapping from `mmap` (`MAP_PRIVATE | MAP_ANON`), exiting 3 on mapping or stdio error and retrying `EINTR` (4).
- Branch and call fields emit uniform 4-byte `BL` instructions (`+-128 MiB` reach); helpers that branch or call spill `x30` onto the 8 MiB Mach-O stack, and user functions pass `x30` in `x27` to `h62` with `x28` flagging tail calls (`h61`) so tail recursion stays O(1) stack and 131,072 recursive frames fit comfortably.
- Both `linux_x86_64/pairs/cumulative.gamma` (`macos`) and `linux_x86_64/pairs/live.gamma` (`macos-live`) work with the backend's generational pair collector.
- `i_limit` caps emitted code at `134,213,552` bytes (`(def i_limit () Int 134213553)`), keeping the 16 KiB-aligned image inside the 128 MiB buffered publication limit and returning exit 254 with no output on overflow.
- Because Apple Silicon requires a valid code signature to `exec` a Mach-O binary, the compiler emits deterministic unsigned `.macho` artifacts (used for byte-exact fixed-point comparison) and realization copies the artifact, sets executable permissions, and applies ad-hoc `codesign -f -s - -i gamma`.

## Cold construction and successor observations

Measured on macOS ARM64 (`Darwin` `arm64`, base `f62818a5664`, audited macOS ARM64 Alpha seed `alpha_arm64_macos` `a8a198082d00...`):

| Command | Observed result |
| --- | --- |
| `python3 tests/bootstrap/independent/source_test.py` | Cold `compiler0.macho` = `compiler1.macho` = `compiler2.macho` byte-exact (56,028 Gamma bytes `722d68b6d4a2...` -> 65,536 Mach-O bytes `5b72f3a3ef78...`, cold build **9.020s**, peak child RSS 35,472 KiB); 40/40 differential semantic controls, 33/33 source rejections, 131,072 call-depth controls, 4/4 macOS boundary controls (exact/adjacent image capacity + closed stdin/stdout -> exit 3); native Alpha-compiler customer (43,933 Gamma bytes -> 65,536 Mach-O bytes `28d18ee44420...`) emitted the byte-exact 211,137-byte Alpha compiler tape (`d494ba8914be...`), rebuilt identically on `alpha_arm64_macos`, and passed 40/40 + 33/33 controls |
| `python3 tests/bootstrap/independent/successor_test.py --reuse-constructed --literals` | Native Delta compiler (152,411 Gamma bytes -> 114,688 Mach-O bytes `4d130b3f9448...` in **0.263s**; 3,082-byte receipt `bbd8d7fa...` in **0.004s**); byte-literals + Epsilon source encoder (7 positive, 10 malformed, 3 role/type refusals); native Epsilon evaluator reconstructed canonical 709,282-byte Gamma receipt (`f32f34b45b3f...`) in **2.116s** -> 507,904 Mach-O bytes (`bef2a847cb1b...`) passing exit, stdin, trap, reject, and malformed-envelope controls (peak child RSS 35,504 KiB) |
| `macos-live` generational pair GC | Fixed point `live1.macho` = `live2.macho` byte-exact (65,536 bytes `12d14b371979...` in 0.40s); 500,000 tail-call + pair-churn program exited 0 with `b"*"` |
| Whole construction deployment (`whole_request.py --deployment-revision f62818a5664`) | 4,596,783-byte `whole.epsilon` -> 30,025,129-byte `omega.delta` -> 80,327,055-byte `omega.gamma` -> **101,482,496-byte** `omega.macho` (`e4bfcaef7e75...`, well below the 128 MiB limit); 1-byte-truncated negative control exited with status 3 (`0003000000`), and exact 2,464,080-byte `product.bin` ran to Product parse status 1 at byte 340,647 (`let \|filesystem\|::ReadDir { cursor } = move directory;`) in 139.893s |

Note on `RLIMIT_AS` boundary testing: macOS rejects lowering `RLIMIT_AS` to 1 GiB inside `preexec_fn` because a forked Python process already maps more than 1 GiB of virtual address space for the dyld shared cache. `source_test.py` therefore runs the exact/adjacent image-capacity and closed stdin/stdout boundary checks on macOS (4 boundary controls, matching Windows).
