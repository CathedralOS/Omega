# macOS ARM64 standalone native Gamma route

`bootstrap/gamma/compiler/macos_arm64/native.gamma` emits standalone macOS ARM64 Mach-O executables directly from the shared Gamma compiler (`compiler.gamma` + `frontend.gamma`), with no Alpha VM, host C/Rust compiler, or linker in generated programs.

Each emitted Mach-O image writes a 640-byte header with 11 fixed load commands (`__PAGEZERO`, `__TEXT`/`__text`, `__LINKEDIT`, `LC_DYLD_INFO_ONLY`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER /usr/lib/dyld`, deterministic zero `LC_UUID`, `LC_BUILD_VERSION` macOS 14.0, `LC_MAIN` with entry offset `0x1000` and an 8 MiB stack, and `LC_LOAD_DYLIB /usr/lib/libSystem.B.dylib`) padded to `0x1000`, followed by an 80-byte startup stub (`n_start`), the emitted ARM64 code, and zero padding to a 16 KiB page boundary. Emitted images carry zero dynamic imports and issue BSD syscalls (`SYS_mmap`, `SYS_read`, `SYS_write`, `SYS_exit`) directly through `svc #0x80`.

Runtime register and memory layout:
- `x19` addresses a zero-initialized register file with 256 64-bit slots on the Mach-O stack (`sub sp, sp, #2048`).
- `x24` holds virtual register 246, the next free byte offset in the value stack. The entry code initializes it before reading input. Push, pop, frame changes and the collector all use this register directly. Slot 246 in the memory table stays unused.
- `x20` holds a 128 GiB private anonymous mapping from `mmap` (`MAP_PRIVATE | MAP_ANON`), exiting 3 on mapping or stdio error and retrying `EINTR` (4).
- Branch and call fields emit uniform 4-byte `BL` instructions (`+-128 MiB` reach); helpers that branch or call spill `x30` onto the 8 MiB Mach-O stack, and user functions pass `x30` in `x27` to `h62` with `x28` flagging tail calls (`h61`) so tail recursion stays O(1) stack and 131,072 recursive frames fit comfortably.
- Both `linux_x86_64/pairs/cumulative.gamma` (`macos`) and `linux_x86_64/pairs/live.gamma` (`macos-live`) work with the backend's generational pair collector.
- `i_limit` caps emitted code at `134,213,552` bytes (`(def i_limit () Int 134213553)`), keeping the 16 KiB-aligned image inside the 128 MiB buffered publication limit and returning exit 254 with no output on overflow.
- Because Apple Silicon requires a valid code signature to `exec` a Mach-O binary, the compiler emits deterministic unsigned `.macho` artifacts (used for byte-exact fixed-point comparison) and realization copies the artifact, sets executable permissions, and applies ad-hoc `codesign -f -s - -i gamma`.

## Wide integer literals

The packed construction input can contain millions of seven-byte words.
Loading each with four moves and a call costs 20 bytes of native code.
For an integer outside the range `-4294967296..4294967295`, the compiler
instead emits a call followed by the eight literal bytes. The helper
loads the value through the link register and advances it past the data
before entering the usual checked push. The assembler counts those eight
bytes in branch distances and the image limit.

Compile [wide_literals.gamma](../../../tests/bootstrap/independent/fixtures/wide_literals.gamma)
with both the Alpha and macOS backends. Input byte zero must yield one
byte `+` and input byte one must yield `*`. The program checks both ends
of the short range, their immediate neighbors and the signed 64-bit limits.

## Value stack boundary

The native push and pop helpers transfer each value and its tag together.
The push checks the new top against the exclusive 128 MiB end before writing.
The [stack fixture](../../../tests/bootstrap/independent/fixtures/stack_boundary.gamma)
uses 98,304 frames to reach the last available slot below the call-depth
limit. With input byte zero it prints `*`. Byte one requires another slot
and must exit 3 with empty output.

The [collector fixture](../../../tests/bootstrap/independent/fixtures/stack_roots.gamma)
fills the nursery as the two children of a pair reach the top of the stack.
It forces a collection and overwrites the nursery before reading all four
values. Both pair policies must print `*` with empty input.

Local reads and writes copy a value and its tag together between the frame
and the operand stack. The [frame test](../../../tests/bootstrap/independent/fixtures/frame_slots.gamma)
swaps a pair and a scalar between parameter positions for 262,145 tail calls,
then reads the suspended caller's original locals. It prints `*` with empty
input under both pair policies.

Tail calls read the parent frame offset before moving the evaluated arguments
into the current frame. The destination starts below the source, so a forward
copy preserves unread slots even when the ranges overlap. The [tail call
test](../../../tests/bootstrap/independent/fixtures/tail_slots.gamma)
goes from one argument to zero and then to five. It prints `*` after reading
the caller's saved pair.

The native `first` and `second` helpers check the tag and replace the top
operand with both words of the selected child. The [projection test](../../../tests/bootstrap/independent/fixtures/pair_projection.gamma)
reads a shared pair through both children and prints `*` with empty input.
One and two bytes of input select a scalar equal to the first heap offset.
Each projection must trap before reading through it.

Run these commands from the repository root after the cold construction
test below. Use a fresh temporary directory for the signed program.

```sh
set -eu
work=$(mktemp -d)
build/independent-native-reference/compiler2 < tests/bootstrap/independent/fixtures/stack_boundary.gamma > "$work/bounds"
chmod +x "$work/bounds"
codesign -f -s - -i gamma "$work/bounds"
printf '\000' | "$work/bounds" > "$work/result"
printf '*' | cmp - "$work/result"
status=0
printf '\001' | "$work/bounds" > "$work/overflow" || status=$?
test "$status" = 3
test ! -s "$work/overflow"
```

## Cold construction and successor observations

Measured on macOS ARM64 (`Darwin` `arm64`, base `f62818a5664`, audited macOS ARM64 Alpha seed `alpha_arm64_macos` `a8a198082d00...`):

| Command | Observed result |
| --- | --- |
| `python3 tests/bootstrap/independent/source_test.py` | Cold `compiler0.macho` = `compiler1.macho` = `compiler2.macho` byte-exact (56,028 Gamma bytes `722d68b6d4a2...` -> 65,536 Mach-O bytes `5b72f3a3ef78...`, cold build **9.020s**, peak child RSS 35,472 KiB); 40/40 differential semantic controls, 33/33 source rejections, 131,072 call-depth controls, 4/4 macOS boundary controls (exact/adjacent image capacity + closed stdin/stdout -> exit 3); native Alpha-compiler customer (43,933 Gamma bytes -> 65,536 Mach-O bytes `28d18ee44420...`) emitted the byte-exact 211,137-byte Alpha compiler tape (`d494ba8914be...`), rebuilt identically on `alpha_arm64_macos`, and passed 40/40 + 33/33 controls |
| `python3 tests/bootstrap/independent/successor_test.py --reuse-constructed --literals` | Native Delta compiler (152,411 Gamma bytes -> 114,688 Mach-O bytes `4d130b3f9448...` in **0.263s**; 3,082-byte receipt `bbd8d7fa...` in **0.004s**); byte-literals + Epsilon source encoder (7 positive, 10 malformed, 3 role/type refusals); native Epsilon evaluator reconstructed canonical 709,282-byte Gamma receipt (`f32f34b45b3f...`) in **2.116s** -> 507,904 Mach-O bytes (`bef2a847cb1b...`) passing exit, stdin, trap, reject, and malformed-envelope controls (peak child RSS 35,504 KiB) |
| `macos-live` generational pair GC | Fixed point `live1.macho` = `live2.macho` byte-exact (65,536 bytes `12d14b371979...` in 0.40s); 500,000 tail-call + pair-churn program exited 0 with `b"*"` |
| Whole construction deployment (`whole_request.py --deployment-revision f62818a5664`) | 4,596,783-byte `whole.epsilon` -> 30,025,129-byte `omega.delta` -> 80,327,055-byte `omega.gamma` -> **101,482,496-byte** `omega.macho` (`e4bfcaef7e75...`, well below the 128 MiB limit); 1-byte-truncated negative control exited with status 3 (`0003000000`), and exact 2,464,080-byte `product.bin` ran to Product parse status 1 at byte 340,647 (`let \|filesystem\|::ReadDir { cursor } = move directory;`) in 139.893s |
| Whole construction deployment (`whole_request.py --deployment-revision 56f1236acb83`, full un-stubbed 4-Build closure) | 2,749,029-byte `product.bin` (`7f8865e0df51...`) -> 5,066,191-byte `whole.epsilon` (`fd69eadf6ffe...`) -> 32,681,928-byte `omega.delta` (`64a2bb073740...`, 197.7s) -> 88,561,196-byte `omega.gamma` (`61b12877babb...`, 174.1s) -> 112,574,464-byte unsigned / 112,794,608-byte ad-hoc signed `omega.macho` (`074471b3b180...`, 381.2s); 1-byte-truncated negative control returned guest status 3 (`0003000000`), and exact `product.bin` emitted a **284,673-byte** `omega0` Alpha bytecode tape (`32be71acca7367b8aa61f66511d58bcae939c4054f3c308572b58eaeebe20a27`) in **2,934.4s**. Stamped onto `alpha_arm64_macos`, `omega0` passed all 16 `authored_build_sources.py` cases (matching Psi), all 6 `alpha_bootstrap` provider/domain cases (matching Psi, `alpha_ref.py`, and `alpha_arm64_macos`), and bit-for-bit `Gen1 == Gen2 == Gen3` fixed-point self-rebuild of `alpha_compiler.omg` + `build.omg` (**229,529 bytes**, `29bf63687b9631d1d17a6726bb013f901109d789e58f98b38536e40779d9339b`) with repeat identity and fresh positive/negative Omega compilations |
| Full multi-unit self-rebuild (`whole_rebuild.py --deployment-revision 2e7be68b84d7bbcb42fd0db6b4cbc0078fb7dfb4`, all 7 authored construction units + full un-stubbed 4-Build closure) | 2,878,315-byte `product.bin` (`c2cc94dcda2d...`, 279 units, 4 Build files, verified byte-for-byte against Git by `deployment_origins.py`) -> 5,208,867-byte `whole.epsilon` (`c858888c6372...`) -> 32,757,509-byte `module.out` (`2559b214768b...`, ~212s) -> 32,868,403-byte `omega.delta` (`69215cc60232...`) -> 90,902,894-byte `omega.gamma` (`9042df59e3d6...`, ~170s) -> 116,768,768-byte unsigned (`dd6a6e39dede...`) / 116,997,104-byte ad-hoc signed `omega.macho` (`a9ab4e909966...`, ~444s); 1-byte-truncated negative control exited guest status 3 (`0003000000`). `whole_rebuild.py` passed end-to-end (`"verified": true`): `D (omega.macho) -> omega-1.tape` (**401,342 bytes**, `cb2bfb4a6a2b57be9123ed803a1a2dd28bf202626043b83b4a016fab5d51e9ad`, **3,459.61s**) -> stamped `omega-1` (`a18e5c5db72f...`) rebuilt the identical `product.bin` to `omega-2.tape` (**374,265 bytes**, `3248cc76a4c0caceb6a569f7cba9a526d84aa99732fe997d06ce7ae5a02a96f0`, **3.58s**) -> stamped `omega-2` (`2059dd0976d2...`) reproduced `omega-3.tape` byte-for-byte (**374,265 bytes**, `3248cc76a4c0caceb6a569f7cba9a526d84aa99732fe997d06ce7ae5a02a96f0`, **3.07s**). Both `omega-1` and `omega-2` passed all fresh controls (`return-42` -> 42, `return-43` -> 43, trailing byte -> 253 with 0 bytes, wrong return type -> 249 with 0 bytes); `omega-2` additionally passed all 16 `authored_build_sources.py` cases (matching Psi) and all 6 `alpha_self_rebuild.py` cases plus `Gen1 == Gen2 == Gen3` (291,313 B), `FullGen1 == FullGen2 == FullGen3` (374,265 B), and `ProductGen1 == ProductGen2 == ProductGen3` (374,265 B, matching `omega-2.tape` SHA-256 `3248cc76a4c0...` bit-for-bit). Scope limit: this is the accelerated native macOS ARM64 compiled route (with ad-hoc `codesign` and host Python framing) for the Alpha construction application (`source/application/construction/`); offline interpreted cold reconstruction and self-hosting the full hosted CLI (`source/application/build.omg`) remain separate open work |

Note on `RLIMIT_AS` boundary testing: macOS rejects lowering `RLIMIT_AS` to 1 GiB inside `preexec_fn` because a forked Python process already maps more than 1 GiB of virtual address space for the dyld shared cache. `source_test.py` therefore runs the exact/adjacent image-capacity and closed stdin/stdout boundary checks on macOS (4 boundary controls, matching Windows).
