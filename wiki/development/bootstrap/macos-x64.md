# macOS x86-64 standalone native Gamma route

`bootstrap/gamma/compiler/macos_x86_64/native.gamma` emits standalone macOS x86-64 Mach-O executables directly from the shared Gamma compiler (`compiler.gamma` + `frontend.gamma`), with no Alpha VM, host C/Rust compiler, or linker in generated programs.

Each emitted Mach-O image writes a 640-byte header with 11 fixed load commands (`__PAGEZERO`, `__TEXT`/`__text`, `__LINKEDIT`, `LC_DYLD_INFO_ONLY`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER /usr/lib/dyld`, deterministic zero `LC_UUID`, `LC_BUILD_VERSION` macOS 14.0, `LC_MAIN` with entry offset `0x1000` and an 8 MiB stack, and `LC_LOAD_DYLIB /usr/lib/libSystem.B.dylib`) padded to `0x1000`, followed by an 80-byte startup stub (`n_start`), the emitted x86-64 code, and zero padding to a 4 KiB page boundary. Emitted images carry zero dynamic imports and issue macOS x86-64 BSD syscalls (`0x020000c5` `SYS_mmap`, `0x02000003` `SYS_read`, `0x02000004` `SYS_write`, `0x02000001` `SYS_exit`) directly via `syscall` with carry-flag error checking and `EINTR` (4) retries.

Runtime register and memory layout:
- `r14` addresses a zero-initialized register file with 256 64-bit slots on the Mach-O stack (`sub rsp, 2048`), sharing the compact x86-64 instruction encodings of `linux_x86_64/native.gamma`.
- `r15` holds a 128 GiB private anonymous mapping from `mmap` (`MAP_PRIVATE | MAP_ANON` = `0x1002`, `fd = -1`), exiting 3 on mapping or stdio error.
- Both `linux_x86_64/pairs/cumulative.gamma` (`macos-x64`) and `linux_x86_64/pairs/live.gamma` (`macos-x64-live`) work with the backend's generational pair collector.
- `i_limit` caps emitted code at `134,213,552` bytes (`(def i_limit () Int 134213553)`), keeping the 4 KiB-aligned image inside the 128 MiB buffered publication limit and returning exit 254 with no output on overflow.
- Emitted `.macho` artifacts are deterministic and unsigned (used for byte-exact fixed-point comparison); realization copies the artifact, sets executable permissions, and applies ad-hoc `codesign -f -s - -i gamma`.

## Trust assumptions

No audited `alpha_x64_macos` seed binary is committed in `bootstrap/alpha/`. Initial `compiler0.macho` construction therefore cross-compiles `macos_x86_64/native.gamma` from an audited host Alpha seed (or another host's native Gamma compiler). Once `compiler0.macho` is materialized, all subsequent self-rebuilds (`compiler1.macho` == `compiler2.macho`) and successor compilations (`delta`, `epsilon`, `epsilon-compiler-p2`, `omega-ocreq`) run natively on Darwin x86-64 without an Alpha seed, host compiler, or linker.

## Observations (Darwin x86-64, base `14a87ae63eaa`)

- **Native Gamma self-rebuild (`macos-x64`)**: `53,347` Gamma source bytes -> `65,536`-byte unsigned Mach-O (`compiler0.macho` = `compiler1.macho` = `compiler2.macho` byte-exact, SHA-256 `fa2a7793fa01e21d25341464de83bf67aa7cb1d8cff66367145cd385bd4562dc`).
- **Generational pair GC (`macos-x64-live`)**: `live1.macho` = `live2.macho` byte-exact (`65,536` bytes, SHA-256 `c17480403a95d039...`); 400,000-pair nursery-overflow churn exited `0` with `b"*"`.
- **Call-depth and boundary controls**: 131,072 recursive frames + 131,073 trap passed (`vm.call_depth_controls`); 4/4 native boundaries passed (exact/adjacent image capacity `code_size` -> exit `254`, `code_size + 1` -> byte-exact match; closed stdin/stdout -> exit `3`).
- **Alpha-targeting Gamma customer**: `57,344`-byte Mach-O emitted the canonical `211,137`-byte Alpha compiler tape (SHA-256 `d494ba8914becd29898d114b6b02f45ab6e328075f7c5bbc912ca2477ba5213a`), byte-identical to macOS ARM64.
- **Native Delta compiler**: `114,688`-byte Mach-O (`94b1f81e5228e349...`) compiled in `0.277s`.
- **Native Epsilon evaluator**: reconstructed the bound `710,112`-byte canonical Gamma receipt (`c9f6044dab7bafe3...`) in `1.973s` -> `593,920`-byte Mach-O (`c6fc63d78e62c2e8...`); all exit, stdin, trap, reject, and malformed-envelope controls passed; `literal_controls` passed (`7` positive, `10` malformed, `3` role-type refusals).
- **Compiled Epsilon-to-Delta and Omega bootstrap compiler (Profile 2)**:
  - `epsilon-compiler-p2`: `1,040,980` B Gamma (`2.68s`) -> `942,080` B Mach-O (`2.77s`, `e06f583c218a81ec...`).
  - `omega_compiler.epsilon` (`4,304,069` B) -> `29,651,179` B Delta module (`297.26s`) -> `58,297,962` B Gamma (`161.35s`) -> `53,055,488` B Mach-O `omega-ocreq.macho` (`207.27s`, `a38591386b8f3310...`).
  - Executing `omega-ocreq` on compiler request v1 `program.omg` (`6 * 7`) emitted the exact canonical `50`-byte Alpha tape (`7f22a6c26b9c2876da3ccba9c62fe1cc071cde61fb31399b0d35fb1fa7ca9cae`) in `0.261s` (exited `42` on the Alpha reference interpreter); changed source (`7 * 7`) emitted a `50`-byte tape exiting `49` in `0.255s`; malformed request (`BAD!`) returned 45-byte `OCOUT` refusal in `0.009s`; syntax error returned 5-byte refusal in `0.050s`.
