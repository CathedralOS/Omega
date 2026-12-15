# Omega-to-Alpha compiler construction

The hosted construction application (`bootstrap/omega/construction/`) reads a
closed set of Omega sources from stdin, validates package ownership, dependency
edges, exact package-relative paths, authored Build source selections, and
`alpha_bootstrap` Console/ProcessExit provider admission before any effects,
then compiles the ordinary source units together into a deterministic executable
Alpha bytecode tape written to stdout.

`build.omg` binds `entry_start` to all six hosted targets (`linux_x86_64`,
`linux_arm64`, `macos_x86_64`, `macos_arm64`, `windows_x86_64`, `windows_arm64`) as well as
`alpha_bootstrap::ProgramEntry`, and connects the bundled `system` package with
`StandardInput`, `StandardOutput`, and `ProcessExit` (selecting `AlphaConsole`
and `NativeProcessExit` on `alpha_bootstrap`).

[main.omg](main.omg) feeds the validated input to [alpha_compiler.omg](alpha_compiler.omg).
[alpha_compiler_core.omg](alpha_compiler_core.omg) holds the compiler state,
lexer, symbol tables and type helpers. The constructor can compile its own
sources to Alpha bytecode. The [hosted Omega CLI](../../../source/application/README.md)
has its own entry point.

## Closed source-set input

Version 1 starts with the little-endian `u32` words `0, 1` followed by
`package_count`, `edge_count`, `unit_count`, `entry_unit`, `entry_name_start`,
`entry_name_end`, and `buffer_length`. The following rows also use little-endian
`u32` words:

- Package rows: `name_start`, `name_end`, `role` (`0` ordinary, `1` core, `2` system).
- Direct dependency rows: `requester`, `target`, `alias_start`, `alias_end`.
- Product source-unit rows: `owner`, `source_start`, `source_end`, `path_start`, `path_end`.
- Exactly `buffer_length` bytes of the shared byte buffer, then EOF.

All intervals are half-open within that single byte buffer. Each path is an
exact package-relative POSIX path with `/` separators and no NUL bytes,
backslashes, empty components, `.`, or `..`.

### Including authored Build sources

Version 2 starts with `0, 2` and the seven version-1 header words, followed by
one additional `u32` word giving `build_unit_count`. The package, dependency,
and Product unit tables follow in the same order, followed by two Build tables
before the shared byte buffer:

| Table | Rows | Words in each row |
| --- | --- | --- |
| Selected Build source | One per package, in requester order | `requester_ordinal`, `build_unit_ordinal` |
| Build files | One per captured file | `supplier`, `source_start`, `source_end`, `path_start`, `path_end` |

Build file ordinals index only the Build file table. The application checks all
ranges, exact package-relative POSIX paths, unique `(supplier, path)` pairs,
and one selection per requester before any output or compilation effects:

- A package selects its own root `build.omg` (`supplier == requester` and exact
  path `build.omg`).
- A package whose captured Build inventory lacks `build.omg` selects
  `defaults/build.omg` from the unique package with role `1` (core).
- Any other selection — including a Build row belonging to another package, a
  nested `sub/build.omg`, a fallback when a local `build.omg` exists, or a
  fallback from a non-core or non-unique core package — exits `253` with zero
  stdout bytes.
- An entry using `ProcessExit`, `StandardInput`, or `StandardOutput` without
  the corresponding `alpha_bootstrap::ProgramEntry` binding, service grant, and
  `AlphaConsole`/`NativeProcessExit` provider selection exits `247` with zero
  stdout bytes.
- A valid closed source set compiles the ordinary units to a deterministic Alpha
  bytecode tape written to stdout and exits `0`.
- The reader streams up to 8 MiB of buffer data and retains up to 512 KiB
  after dropping bundled source bodies. This arena includes the paths, names,
  ordinary source units and retained Build files. Each ordinary source unit
  can contain up to 256 KiB. Exceeding a limit exits `252` with zero stdout
  bytes.

## Construct the actual compiler

The current limits are 64 packages, 256 direct dependencies, 512 Product units
(including up to 64 ordinary source units),
512 Build files, 224 scalar constants, 256 fields across all records,
2,097,144 bytes per record including field alignment,
1,024 machines (including nested machines), 48 parameters per machine,
a 384 KiB Alpha tape buffer, and 256 bytes per package name or alias.
The packet reader decodes its four-byte words directly so the
compiler can rebuild from its complete ordinary package within the retained
source limit. The standalone adapter selects its direct dependencies from
`tests/bootstrap/independent/construction.dependencies` in the source revision.

Build the native construction binary and run both the authored-Build native/Psi
conformance suite and the `alpha_bootstrap` provider + Gen1 → Gen2 → Gen3
self-rebuild and repeat-output suite:

```sh
./target/debug/omega build --build-dir target/construction-bin bootstrap/omega/construction/build.omg < /dev/null
python3 tests/bootstrap/construction/authored_build_sources.py \
  --omega ./target/debug/omega \
  --binary target/construction-bin/omega-program
python3 tests/bootstrap/construction/alpha_self_rebuild.py \
  --omega ./target/debug/omega \
  --binary target/construction-bin/omega-program
```

The authored Build suite generates its 16 named packets with the independent
Omega writer in [authored_packets](../../../tests/bootstrap/construction/authored_packets).
Send a case name on stdin to save a single packet.

```sh
printf '%s\n' valid_authored_build | ./target/debug/omega run tests/bootstrap/construction/authored_packets/build.omg > valid_authored_build.stdin
```

The Python driver supplies those bytes to both engines and checks each exit,
stdout and stderr. The Alpha self-rebuild test still constructs its compiler
input independently of the hosted fixture writer.
