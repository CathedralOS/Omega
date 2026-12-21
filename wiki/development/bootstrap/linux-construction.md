# Historical Linux x86-64 self-rebuild

The Epsilon-written compiler built the Omega construction application from
368 Product units and three Build sources. That first Alpha compiler rebuilt
itself from the same 3,946,526 bytes. Its successor repeated the build and
produced the identical 320,069-byte tape.

The [retired application](https://github.com/CathedralOS/Omega/blob/6d865a5b499c24c066eb523bd908cedf7308b8f6/tests/bootstrap/independent/WHOLE_REQUEST.md#verify-the-omega-self-rebuild) compiled itself. [Building the hosted Omega compiler](../../../bootstrap/omega/README.md) remains open. Use the tools and paths from the pinned checkout for the historical commands below.

## Reproduce the run

Start in a clean Linux x86-64 checkout at
`910b7bff18984529234c33e6d1ca33a5c9ece85b` with the deployment commit
below available locally. This pins the bootstrap sources separately from
the Omega program they compile. The recorded run used the pre-merge
deployment. Regenerating the packet at the public merge below reproduced
every byte, including the embedded request in `whole.epsilon`.

Use an executable temporary filesystem. The [native launcher](../../../tests/bootstrap/linux_x86_64/README.md#audit-the-native-entry)
and its embedded Alpha and Beta binaries, the Linux host, Git and the
Python packaging, execution and comparison tools are trusted here. The
compiler stages run without a Rust-built Omega compiler. The ordinary
Gamma compiler builds the lower stages. The final Gamma compilation uses
[live pairs](../../../tests/bootstrap/linux_x86_64/README.md#pair-storage)
to reclaim storage while the constructor runs.

```sh
set -eu
test "$(git rev-parse HEAD)" = 910b7bff18984529234c33e6d1ca33a5c9ece85b
deployment=5f5d059a2e6bfd8169b1edfdf3cd69ea1d29eb1d
work=$(mktemp -d)
echo "$work"
tools=tests/bootstrap/independent
omega build --build-dir "$work/bin/route" tests/bootstrap/route/cli/build.omg
omega build --build-dir "$work/bin/whole" "$tools/whole_request/cli/build.omg"
omega build --build-dir "$work/bin/delta-lit" "$tools/delta/delta_literal_compiler/cli/build.omg"
"$work/bin/route/omega-program" "$work/fresh" --case stdin \
  --gamma native --delta native --epsilon native --profile construction
tests/bootstrap/linux_x86_64/bootstrap --live-pairs "$PWD" "$work/live"

run="$work/whole"
"$work/bin/whole/omega-program" "$run" --deployment-revision "$deployment"
"$work/fresh/epsilon-compiler.elf" < "$run/whole.epsilon" > "$run/module.out"
"$work/bin/whole/omega-program" "$run" --frame-result "$run/module.out"
mkdir "$run/stages"
ln -s "$work/fresh/cold/gamma-compiler" "$run/stages/gamma-compiler"
ln -s "$work/fresh/delta-compiler.elf" "$run/stages/program"
"$work/bin/delta-lit/omega-program" "$run/stages" "$run/packed" \
  --controls --request "$run/omega.dcreq"
"$work/live/gamma-compiler" < "$run/packed/product.gamma" > "$run/packed/omega"
chmod +x "$run/packed/omega"

# Historical self-rebuild check (`whole_rebuild.py` at 910b7bff1898; superseded on main by `tests/bootstrap/independent/whole_request/`):
"$work/packed/omega" < "$run/product.bin" > "$run/omega-1.observation"
```

## Check the outputs

The first build took about 79 minutes of wall time on the measured host.
Each self-build took about seven seconds. Inspect `rebuild/result.json`
for process exits, streams and per-stage timings. The constructor returned
a five-byte success header followed by the first tape. The table hashes
the tape after removing that header.

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Frozen deployment | 3,946,526 | `6c544dd85bb70125a378b014526c35df3b2a6becf9e9d09ddeaa22e1c9d1f4fa` |
| Epsilon compiler sources for Omega | 3,503,762 | `bf2b1193cacdb8de6bb3c75fba42703566756960d77fdf91470569df6472a54b` |
| Constructor with embedded deployment | 7,829,762 | `b9262c198d98ecd76cfe067b0ca13b5f8e3fb5d9dffe7fdda93a886aa13f70f5` |
| Packed Gamma program | 60,582,643 | `490e6f3ca20871507c052b9eb05c519330f0c85d7c8a1e79dd07606ea7520302` |
| Linux constructor | 61,164,768 | `eca66301596ed023301140d4e85a14df270c3139248893756ef27a7b066ab6ba` |
| `omega-1.tape` emitted by the Epsilon implementation | 351,270 | `2f3b1952541b00a1467c56c92f9bf4cc661090e8e30ab5fb96cd0b87604767c0` |
| `omega-2.tape` and `omega-3.tape` emitted by Omega | 320,069 | `4c17984dbd79b1754116e0dbe22280e947d581f5b73fb83ecf5ae85f91dc29e1` |

A fresh seed build reproduced both Gamma compilers and the Delta and
Epsilon executables used above byte for byte. Both Omega generations
compiled fresh programs that exited 42 and 43. They refused a trailing
byte with exit 253 and a Boolean returned from a byte entry with exit
249. Neither refusal emitted a tape.

A separate replay with the [whole-rebuild harness](https://github.com/CathedralOS/Omega/blob/6d865a5b499c24c066eb523bd908cedf7308b8f6/tests/bootstrap/independent/WHOLE_REQUEST.md#verify-the-omega-self-rebuild)
at `caa9bfe544bcbd163b6a55b32fbffad910803fb6` added the
`record_operands` and `byte_call_results` fixtures. Including the four
controls above, both compilers agreed on 11 programs and 21 refusals.
To include those fixtures in a fresh run, use that harness revision for
the final `whole_rebuild.py` command and append
`--compiler-cases record_operands --compiler-cases byte_call_results`.
Keep the constructor and deployment pinned as above.
