# Dungeon Crawler CLI Sample

This sample explores Omega as a console program rather than a windowed game.

The closed-stdin oracle is the complete `expected_stdout.txt`; `input.txt` is
empty. The separate `help_exit.stdin` route has its complete output in
`expected_help_exit_stdout.txt`. From this folder, run both cases once per engine, using a fresh output directory for each run:

```sh
omega run --input input.txt --input help_exit.stdin --outputs build/acceptance-native build.omg
omega run --input input.txt --input help_exit.stdin --outputs build/acceptance-psi build.omg
```

To compare the published native program with the interpreter, run
`./target/release/xtask sample-gate --filter samples/cli/games/dungeon_crawler_cli` from the repository root.

Both cases must exit zero in both engines. In each output directory, compare `input.stdout` with
`expected_stdout.txt` and `help_exit.stdout` with
`expected_help_exit_stdout.txt`. These authored
oracles include the opening room, paths, command help, prompts and goodbye.

For `CANONICALIZE-SCALAR-RANGE-CONTRACTS`, `Level.room_count` and both private
lookup inputs retain the original upper bound 16 as ordinary requirements.
The five original command-count contracts and two maze index/result bounds
remain. Two old private `last_index` formals are now locals computed from the
same captured `count`: the preserved nonzero lower and upper bounds establish
`count - 1` in 0 through 255 or 254 before indexing. Every old caller supplied
that same expression, without intervening effects. This reconciles those
private call paths while keeping the current command-processing algorithm.

What it is trying to prove:

- the selected entry machine owns the mutable `Main` state throughout the game loop
- console input/output goes through the standard library `Console` boundary
- room entry is explicit and visible in the state graph
- level data can be hardcoded without hardcoding traversal logic
- the game loop can act like a render loop where each submitted line advances a frame
- user input drives explicit `transition` dispatch
- invalid input can loop back without hidden branches

## Runtime acceptance

The October runs below exercised closed stdin and help/exit on macOS ARM64 and
Windows x86_64. The authored Build binds `entry_start` on five hosted targets.
Check each output against its transcript as well as its exit status.
[Build](build.omg) · [Native compiler](../../../../source-rust/subsystems/compiler/psi-to-code/README.md) · [Release criteria](../../../../wiki/drafts/reference/rust_compiler_completion.md)

The intended interactive path accepts commands at a live terminal. The closed-
stdin acceptance case instead reaches EOF at the first prompt and should exit
with status 0. Never run a stale image after a failed build.

Run the actual product command from the repository root (POSIX shell):

```sh
omega run samples/cli/games/dungeon_crawler_cli/build.omg </dev/null
printf 'help\nexit\n\n' | omega run samples/cli/games/dungeon_crawler_cli/build.omg
```

Both cases should exit 0 after the initial room and goodbye output; the second
also prints command help.

Verified on 2026-10-16 on macOS ARM64 through the native/Psi comparison with the
optimized Rust reference compiler (`CARGO_PROFILE_DEV_OPT_LEVEL=1`). Closed
stdin and scripted `help\nexit\n\n` each returned 0 natively and in the Terminal
interpreter with identical output. Both printed the authored opening room and
goodbye; the scripted route repeated command help. Compilation plus execution
took 18.42 seconds for EOF and 19.68 seconds for help/exit after package review.
These observations cover those two routes, not every gameplay path or another
host, and are not a controlled performance comparison.

Verified on 2026-10-16 on Windows x86_64 with the optimized Rust reference
compiler (`CARGO_PROFILE_DEV_OPT_LEVEL=1`). Closed stdin printed the authored
opening room and goodbye before exit 0 in 15.80 seconds. Scripted
`help\nexit\n\n` input repeated the command help and exited 0 in 20.91 seconds.
These times include compilation and execution; the preceding package refresh
took 38.67 seconds. The recorded runs used either closed stdin or a byte pipe. Other gameplay paths and hosts remain unverified
by this run.

The existing sample gate reads the standalone `Expected exit` and
`Expected output contains` lines in [main.omg](main.omg). Its closed-stdin
oracle requires the generated room description, not just exit 0: native lookup
previously lost the description while the process still exited successfully.

The historical timings above include compilation on their stated revisions.
Run the separate help/exit input to exercise command dispatch.

Current state cycle:

- enter a room
- render the room through the CLI view
- read a user command
- classify the command into owned navigation data
- move if the command names an adjacent room
- render room details for `look` or `info`
- render command and exit help for `paths` or `help`
- otherwise render an invalid-command message and ask again
- complete back to parent control flow from the terminal game state

Sample layout:

- `main.omg`: process-level runner
- `game/`: submitted-input game loop and frame advancement
- `view/`: CLI rendering over dungeon snapshots
- `dungeon/`: dungeon state and domain mutation
- `generation/`: small deterministic dungeon generation
- `rooms/`, `inventory/`, `events/`, `combat/`, `player/`, `enemies/`,
  and `rewards/`: domain-owned models plus their behavior

The Build grants the system dependency standard input, standard output and
process exit. It binds the same entry on Windows x64/ARM64, Linux x64/ARM64
and macOS ARM64. The target supplies the console and process-exit providers.
The runtime results above identify the hosts actually exercised.

Build output:

- `build/`: ignored local phase artifacts and executable output generated by
  the compiler beside this sample's entrypoint
