# Cold bootstrap test launcher for Linux x86-64

Run the checked-in binary with the repository root and a new output directory.
By default it builds `gamma-compiler`, which reads Gamma source on stdin and writes a
standalone Linux x86-64 executable to stdout.

```sh
tests/bootstrap/linux_x86_64/bootstrap . /tmp/omega-gamma
```

This runs offline with an empty `PATH`. It requires Linux x86-64, disk space
for intermediate stage files, execute permission in the output directory,
and the same virtual memory setup as the Alpha seed.

### Build a supplied Gamma program in the same command

Pass a third argument to supply a complete Gamma source file. The driver copies
its bytes to `program.gamma` before building the compilers, then runs
`gamma-compiler` on that copy. If compilation succeeds, it writes the native
`program` executable. If the program is invalid, the rebuilt Gamma compiler
remains available and the driver exits with the compiler's error status.

### Build the Delta compiler from its source tree

Pass `--delta` to read the Delta compiler entry and its source manifest
from the source root. Each member path resolves relative to the manifest.
The driver joins the entry and members in order with no separator, saves the
result as `program.gamma`, and compiles it to `program`.

```sh
tests/bootstrap/linux_x86_64/bootstrap --delta . /tmp/omega-delta
```

The driver validates the manifest header and row format, strictly increasing
IDs, unique relative Gamma paths, regular files, source bytes, and each
member's declared length and SHA-256 as it copies the source. A mismatch stops
construction before the driver publishes `program.gamma` or runs Beta. It rejects
symlinks in member paths. To check the directory inventory as well, pack the
same input with `xtask` and compare it to the driver's copy:

```sh
./target/release/xtask source-closure bootstrap/delta/compiler/implementation/implementation.gamma.sources \
    /tmp/audited-delta.gamma --prefix bootstrap/delta/compiler/delta_compiler.gamma
cmp /tmp/audited-delta.gamma /tmp/omega-delta/program.gamma
```

[Delta source ownership](../../../bootstrap/delta/compiler/README.md)

### Compile Gamma source emitted by the supplied program

Pass a final optional argument to supply stdin for the `program` built in the
previous step. The driver saves those bytes in `program.input`, runs `program`
on them, and feeds its output to the rebuilt Gamma compiler. It saves the
intermediate output as `producer.output`. When Gamma accepts it, the driver
writes the native executable `successor`.

For example, the Delta compiler can emit the Gamma source for the Epsilon
evaluator from a canonical Delta compilation request:

```sh
tests/bootstrap/linux_x86_64/bootstrap --delta . /tmp/omega-epsilon /path/to/epsilon-request.bin
```

That request packs the 16-byte DCREQ header, the ordered Delta source of
the Epsilon evaluator and its entry, and the Gamma support bytes. The
[successor test](../../../wiki/development/bootstrap/native.md#native-successor-customers) writes
this file to `build/independent-successors/epsilon-request.bin`, or a source
archive can provide it alongside the checkout. The command reads those bytes
directly offline. Because the native `successor` already embeds the Gamma
program, its stdin starts at the sealed `EEREQ` header.
[Epsilon evaluation request](../../../bootstrap/epsilon/interpreter/EVALUATOR_ENTRY.md)

### Run the compiled Alpha tape route

Pass `--alpha` before the source root to use the Gamma-to-Alpha backend
instead of native ELF. For example, to build the Epsilon evaluator from
the same Delta source tree and request:

```sh
tests/bootstrap/linux_x86_64/bootstrap --alpha --delta . /tmp/omega-epsilon-alpha /path/to/epsilon-request.bin
```

This selects `gamma/compiler/alpha/alpha_backend.gamma` and stamps every
generated tape into the Linux Alpha seed. The evaluator produces `gamma0.tape`,
and two self-rebuilds produce `gamma1.tape` and `gamma2.tape`. The driver verifies
that all three stamped executables match byte for byte. The final `gamma-compiler`
reads Gamma source on stdin and writes an Alpha tape. With optional inputs, the
driver also writes `program.tape` and `successor.tape`, along with runnable
`program` and `successor` executables (the Delta compiler and Epsilon evaluator
above). Run `successor` with the same sealed Epsilon request used on the native
route. Each tape must fit inside the seed's 16 MiB slot, including its four-byte
length. [Compiled VM](../../../wiki/development/bootstrap/compiled-alpha.md)

## Follow the construction

1. The driver embeds the audited Linux Alpha executable and the trusted
   1,773-byte Beta tape. Its assembly source includes both halves of the
   original ELF around the 16 MiB zero-filled tape section. The driver
   recreates that section as a sparse file, stamps the tape, and runs
   `beta-seed` on `beta_compiler.beta`. Every output byte must match the
   trusted tape before the rebuilt Beta is allowed to run.
2. The rebuilt Beta compiles `gamma_evaluator.beta` to `gamma.tape`. The
   driver stamps that tape into the same Alpha executable to build
   `gamma-evaluator`.
3. The driver joins `gamma/compiler/compiler.gamma`, `gamma/compiler/frontend.gamma`,
   and the chosen backend with single newlines. Linux uses
   `gamma/compiler/linux_x86_64/native.gamma` and the selected pair policy.
   Alpha uses `gamma/compiler/alpha/alpha_backend.gamma`.
   It writes the four-byte little-endian source length, that joined source, and
   a second copy as input. The evaluator runs this request to emit `gamma0`
   (stamping its tape on the Alpha route).
4. `gamma0` compiles the joined Gamma source to `gamma1`, which compiles the
   same source again to produce the final executable. The driver checks that
   both rebuilds match byte for byte before publishing `gamma-compiler`. All
   intermediate tapes, requests, and executables stay in the output directory
   for inspection.

Each stage writes to a blocking pipe. The driver checks disk writes and waits
for each child process to finish before renaming its output. If a run fails,
the new output directory stays on disk for debugging, including any
`stage.partial` file. Every new run requires a fresh directory.

## Pair storage

The default Linux backend charges every Gamma pair allocation against the same cumulative budget as the evaluator. A long compilation can exhaust this budget even after most of those pairs have become unreachable. For that workload, build the native Gamma compiler with the live-storage profile.

```sh
tests/bootstrap/linux_x86_64/bootstrap --live-pairs . /tmp/omega-gamma-live
```

Programs emitted by this compiler use an 8 MiB nursery and two equal banks in the existing pair area. A full nursery triggers tracing from the tagged stack. When the first bank has insufficient room for a nursery, the collector copies all reachable pairs through the second bank. If the live graph exceeds the bank during that copy, the program exits 252 and discards buffered output. Either profile can construct Delta by passing `--delta` after the profile option. The cold test exercises the two profiles with a 16-slot heap. [Default policy](../../../bootstrap/gamma/compiler/linux_x86_64/pairs/cumulative.gamma) · [Live-storage policy](../../../bootstrap/gamma/compiler/linux_x86_64/pairs/live.gamma)

## Audit the native entry

Constructing the Gamma compiler depends only on the Linux kernel, the
checked-in driver, its embedded Alpha and Beta binaries, and the supplied
compiler and evaluator sources. Rebuilding Beta from source checks the Beta bytes; the Beta audit
and Alpha spec explain what they do. The driver only handles file I/O, process
spawning, framing, byte comparisons, and optional Delta manifest packing with SHA-256 checks. Because
a modified driver could swap stages, its binary is part of the native trust root.
[Alpha](../../../bootstrap/alpha/README.md) · [Beta audit](../../../bootstrap/beta/AUDIT.md) · [Gamma compiler](../../../wiki/development/bootstrap/native.md)

The launcher is freestanding C with an assembly entry point for Linux syscalls.
To verify the binary from source, run this command from the repository root
with GCC 14.2.0 and GNU binutils 2.44 (these tools are only needed to rebuild
the driver itself, not during compiler construction):

```sh
gcc -std=c11 -Os -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables \
    -fno-pie -no-pie -nostdlib -static -Wl,--build-id=none,-s -Wall -Wextra -Werror \
    tests/bootstrap/linux_x86_64/entry.s tests/bootstrap/linux_x86_64/construct.c -o /tmp/omega-bootstrap
cmp /tmp/omega-bootstrap tests/bootstrap/linux_x86_64/bootstrap
```

To inspect labeled functions, drop `,-s` from the linker flags and run
`objdump -d /tmp/omega-bootstrap`; its `.text` bytes match the stripped binary.

The Linux test script checks every stamped image against the audited seed,
verifies each static executable, compiles two modified Gamma programs, runs
them on different inputs, and tests malformed inputs. Build and run
`tests/bootstrap/linux_seed_construction/build.omg` for native images or with
`--alpha` for Alpha tapes:

```sh
omega build --target linux_x86_64 --build-dir /tmp/linux-seed-construction tests/bootstrap/linux_seed_construction/build.omg
/tmp/linux-seed-construction/omega-program        # native images
/tmp/linux-seed-construction/omega-program --alpha
```

Add `--delta` to also test the Delta source tree, malformed manifests, and
compiling and running a Delta program.

Every profile checks the rebuilt Beta tape against the admitted tape and
checks the generated Gamma evaluator against its recorded length and digest. It checks their stamped
executables against the Linux Alpha seed, reconstructs the exact compiler
request, and compares all three Gamma images. The Omega test executable runs these
checks outside the construction. The launcher
and its children receive an empty search path or environment.

A passing `--delta` test reaches a compiled Delta customer. It does not
establish an offline Omega self-rebuild. The interpreted
[Omega executable gate](../interpreted/omega-executable/run.sh) checks a
separate route, and its `--identity` mode checks inputs without executing them.
