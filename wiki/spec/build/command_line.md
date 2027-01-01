# Command-line tools

The `omega` CLI routes requests to the compiler, execution, package, Psi inspection, and source-editing subsystems. The dispatcher handles argument parsing and output formatting; each owning subsystem handles semantic analysis, validation, and edits. Subcommands never assemble private compiler pipelines.

## Command vocabulary

Compilation and execution stay flat top-level commands. All other tools use `omega <subsystem> <action>`, even when a subsystem has only one action. The source subsystem owns operations on authored source files, including parsing and rewriting. The CLI routes every action to its owner.

```text
omega build [--validator <ExactName>]... [--every-validator] <root.omg>
omega --emit-psi <file.psi> [--omit-proof-certificates] [--max-psi-output-bytes <bytes>] <root.omg>
omega --trusted-artifact <manifest-id> [--max-psi-input-bytes <bytes>] <program.psi>
omega --check [--floor-only] [--verify] [--validator <ExactName>]... [--every-validator] [<root.omg>]
omega build --list-profiles <root.omg>
omega build [--profile <name>] [--allow Network] [--allow ProgramLaunch] <root.omg>
omega build [--tests | --compare-tests] [--group <ExactGroup>]... [--tag <ExactTag>]... [--exclude-tag <ExactTag>]... <root.omg>
omega run --tests [--group <ExactGroup>]... [--tag <ExactTag>]... [--exclude-tag <ExactTag>]... <root.omg>
omega run [--profile <name>] [--target <name>] [--run-allow ProgramLaunch] <root.omg> [-- <guest-argument>...]
omega run [--target <name>] [--max-psi-input-bytes <bytes>] [--run-allow ProgramLaunch] <program.psi> [-- <guest-argument>...]
omega source parse [--] <file>
omega source format [--check] (--stdin | [--] <path>...)
omega source analyze (<root.omg> | --artifact <file>) [--target <name>] [--summary | --details | --finding <number>] [--timings] [--wire <new-file>] ...
omega source complexity [--compare <baseline.omg> [--measurements <file.tsv> [--baseline-binary <file> --candidate-binary <file>]]] [--helper <qualified>] [--machine <qualified>] [--target <name>] [--budget <units>] [--analysis-limit <steps>] <root.omg>
omega source rewrite <ExactRule>... [--target <name>] [--check] <root.omg>
omega packages audit --kind <local|git> <locator> [--rev <revision>]
omega packages audit [--project <directory>] [--target <name>]... [--details] ...
omega packages install <source> ...
omega packages update [package-or-alias...] ...
omega psi inspect --machine <qualified> [--target <name>] [--output <file>] <root.omg>
omega psi inspect --artifact <file> [--max-psi-input-bytes <bytes>] [--emit-observation-profile <new-file> | --verify-observation-profile <file>]
omega chi admit [--target <name>] <file.chi>
omega chi compile-psi [--target <name>] --output <file.psi> <file.chi>
omega chi compile-native [--target <name>] --output <image> <file.chi>
omega chi compile-provider [--target <name>] --output <image> --wire <description> <file.chi>
```

`omega chi` invokes the checked Chi-to-Psi and Psi-to-native compiler pipeline directly on a serialized `.chi` wire module, defaulting `--target` to the host target profile. `admit` validates the wire module, `compile-psi` emits a checked Psi artifact (`--output`), `compile-native` emits a standalone native image (`--output`), and `compile-provider` emits a paired native provider image (`--output`) and verified `OMGCMPD\0` component description (`--wire`).

Publishing native output from Omega source requires the `build` command. A source path alone, with or without compilation options, is a usage error. Checking source, emitting Psi and compiling a trusted Psi artifact keep their explicit top-level flags.

These forms show command routing rather than an exhaustive list of options. See [Build profiles](#build-profiles) and [argument forwarding](#build-arguments) for project-defined input. `omega build` and `omega run` share [initial entry selection](#build-first-entry-selection). `--allow Network` lets the root Build use an admitted live network provider; without it, the root stays offline. The Build itself supplies destination peers and payload limits in Omega code. Each dependency Build needs explicit [delegation at registration](scoped_execution.md#live-networking-in-a-build). `--allow ProgramLaunch` lets the root Build invoke executables from its [mapped Build directories](program_launch.md#grant-and-delegation) (or an embedding host's explicit launch table). `omega build --compare-tests` runs [native/Psi comparison of registered tests](testing.md#comparing-native-and-psi-tests).

`--emit-psi` writes the compiled Psi artifact within the destination's capacity. Pass `--max-psi-output-bytes` to set an inclusive output byte limit, and pass `--max-psi-input-bytes` on the receiving host to set an inclusive input byte limit when it [loads the artifact](embedding.md#loading-and-preparation). Both flags take a nonnegative decimal byte count; omitting a flag leaves that limit uncapped.

`--emit-psi` includes the [modular proof ledger](compiler_storage.md#modular-proof-reuse) by default. For a one-shot script, `omega --emit-psi script.psi --omit-proof-certificates script.omg` saves the same checked program without the trailing ledger. The output limit applies to the bytes actually saved. The flag may appear once and requires `--emit-psi`. The resulting file supports inspection and interpretation under the usual host policy. A verifier that needs ledger certificates must refuse it. [Named mathematical exports](../terminal-psi/product.md#named-mathematical-exports) survive ledger omission and count toward the same byte limits.

`omega source analyze` inspects a checked product or a saved Psi module. Source input runs the usual Build and compile-time evaluations without invoking the application. Findings are advisory. A source or portable publication refusal retains its compiler diagnostic and exit status. Target-only checks performed during native admission still require a native build. The default lists up to three examples per selected rule. Use `--summary` for counts, `--details` for every finding or `--finding <number>` for one. Use `--timings` for stage progress and measurements on standard error. The optional `--wire` file always contains the complete selected report. See the [analysis guide](../../../source-rust/subsystems/source/analysis/README.md) for thresholds, coverage and binary encoding.

`omega source complexity` inspects published Psi for a checked source product and reports advisory logical work ceilings and traversal attribution. Reports have no authority in checking, optimization, admission, proof discharge, or execution. Use `--machine <qualified>` to publish a chosen entry instead of the default product entry, `--helper <qualified>` to analyze one machine already present in the published module, `--target <name>` to select the target profile, `--budget <units>` to compare a numeric ceiling against a work threshold, and `--analysis-limit <steps>` to bound post-publication exploration. Standalone queries print the advisory report and exit with status 0 even when the report is unknown or exceeds `--budget`. A source or portable publication refusal retains its compiler diagnostic and exits with status 1 (`Reject`), 2 (`Incomplete`), or 3 (`InternalFailure`); invalid command usage exits with status 64, and missing or ambiguous `--helper` selections exit with status 1. Pass `--compare <baseline.omg>` to publish baseline and candidate roots sequentially, emit enforceable comparison identity headers (`format`, `target`, `compiler`, `selection`, `psi`, and `optimizations`), and compare structured evidence: matching complete evidence exits with status 0 (`Unchanged advisory evidence`), while any evidence change, incomplete analysis, or measured regression exits with status 1 (`Review required`). Pass `--measurements <file.tsv>` with `--compare` to screen external benchmark rows whose version-2 header must match every enforceable identity line and declare non-zero 64-character lowercase hexadecimal native binary digests plus single-line `declared_hardware` and `declared_environment` metadata; Omega labels unverified binary digests and host or environment fields explicitly as producer-declared and unverified, while passing paired `--baseline-binary <file>` and `--candidate-binary <file>` verifies the declared digests by computing BLAKE3 over both files and refuses any mismatch with status 1. See the [complexity guide](../../../source-rust/subsystems/source/complexity/README.md) for traversal modeling, work schedules, and measurement rows.

`omega source parse` checks the syntax of the entire file. It exits silently with status 0 on success, writes file-read, lexer, and parser errors to stderr with status 1 (including path, one-based line and byte column, and byte range), and exits with status 2 on invalid usage. Pass `--` before a filename starting with a dash.

`omega source format` formats Omega source under the compiler's canonical rules. It preserves comments and literal spellings and verifies tokens and comments before writing.

When a machine or declaration has one or more header clauses, the opening `{` starts its own line at the declaration's indentation. A return type alone does not count as a clause. Headers without clauses and control flow such as `transition` keep the brace on the same line unless a comment intervenes. A terminating `;` stays with the last clause when possible.

- With one or more paths, it updates files in place and recursively formats `.omg` files under named directories. Use `--` before paths beginning with a dash.
- With `--stdin`, it reads one source from standard input and writes the formatted text to standard output, including when the text is unchanged. Paths and `--stdin` are mutually exclusive.
- With `--check`, it leaves files untouched and writes no source to standard output. It reports each input needing formatting on standard error, using `<stdin>` for standard input.

The command exits with status 0 on success, 1 for a read, parse, or write error or when `--check` finds a change, and 2 for invalid usage.

In the [source-based workflow](../packages/staged_inputs.md#installing-and-updating), `omega packages`, `omega packages help add`, and `omega packages help update` explain how to edit the consuming stage. The version 4 package manager accepts these acquisition, review, resume, and discard commands:

```text
omega packages install <source> [--rev <revision>] [--package <declared-name>] [--as <alias>]
omega packages update [package-or-alias...] [--to <revision>]
omega packages install --resume
omega packages update --resume
omega packages <install|update> --discard-review
```

`--as` picks the requester's local alias for the dependency (defaulting to its declared name). `--resume` continues the operation after `pending` entries in the review document have been changed to `accept` or `reject`, and `--discard-review` cancels it without modifying accepted files. `--offline` restricts acquisition, resume, and historical-source diagnostics to local sources and cached recorded Git pins; it skips no checks and never authorizes a cached branch for a new selection. Package audit keeps its project targets, details, offline, and Build-input options, and Psi inspection keeps both source-machine and artifact forms.

With no explicit root, `omega --check` searches the current directory and its ancestors for `build.omg`. One match selects that entry; zero matches report a missing enclosing entry; multiple matches require an explicit path before anything runs. Passing a workspace catalog checks every declared member as a [validation subject](validation_subjects.md), while passing one member's entry checks only that member. `--verify` withholds trust acceptance and re-verifies without widening the subject set.

`--verbose` is a global CLI flag accepted in any non-value argument position outside forwarded sections (such as after `--`, after an option taking a value, or in guest arguments forwarded to `omega run`). By default, long diagnostic messages are shortened and repeated diagnostics with the same cause are grouped under one representative with a count of omitted entries; passing `--verbose` prints every diagnostic in full, including every grouped member. It skips no checks, alters no semantics, and preserves the command's exit status.

Locator audit inspects a package source rather than editable program text. `--kind` selects locator inspection and is required with a locator; `--rev` applies only to locator mode. The CLI rejects combinations that mix locator flags with project-audit-only flags. Without a locator, audit inspects the named project or defaults to the current directory. Inspection never accepts package changes.

Each operation has exactly one public spelling, with no compatibility aliases.

## Build profiles

A project can expose a finite set of named ways to build. Each profile is
an ordinary free machine in the initial Build file. The existing `build`
machine is `default`. A machine named `build_profile_shipping` declares
the profile `shipping`. Use ordinary calls to share settings between them.

```omega
machine build(builder: @mutable BuildPlan) {
    configure_application(builder)
}

machine build_profile_shipping(builder: @mutable BuildPlan) {
    build(builder);
    Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);
}
```

```text
omega build --list-profiles build.omg
omega build --profile shipping build.omg
omega run --profile shipping build.omg --build-args --version 1.2.3 -- --fullscreen
```

- `--list-profiles` takes just the initial source path. It parses that file
  and prints one name per line, default first and then declaration order.
  It does not evaluate a Build, resolve dependencies or certify that the
  machines type-check.
- On a source build or run, `--profile <name>` selects exactly one entry
  before evaluation. Match the full suffix exactly, including case. Reject
  empty, unknown, repeated or ambiguous selections. Saved Psi has no Build
  to select. Program arguments after `--` remain literal.
- Named entries require a free `build` in that file. A file using the
  implicit Build offers just `default`. An empty suffix and
  `build_profile_default` are invalid in an authored Build. Imported,
  attached and nested machines never introduce profiles.
- The selected machine has the same signature, checking, grants and
  publication obligations as `build`. Selection changes the initial
  declaration identity. It uses the same plan parameter and grants. Omitting
  `--profile` selects `default`. There are no built-in optimization presets.
- A profile can call another like any other machine. Only explicit calls
  compose settings, in program order. A profile can choose an interpreted
  successor entry. That stage follows the ordinary handoff, and dependency
  Builds select their own defaults. Profile names never propagate by
  ambient lookup. Target selection remains independent.

## Build arguments

```text
omega build [options] [--profile <name>] <root.omg> [--build-args <argument>...]
omega build [options] [--profile <name>] <root.omg> [-- <argument>...]
omega run [options] [--profile <name>] <root.omg> [--build-args <argument>...] [-- <guest-argument>...]
```

After the source path, `--build-args` ends compiler option processing. On
`omega build` the remaining tokens belong to Build. A single `--` can start
the same section. On `omega run` the first `--` starts the interpreted
program's arguments, even when the Build section is absent. Saved Psi has
no Build activation and rejects a Build section.

```text
omega run build.omg --build-args --renderer vulkan -- --fullscreen
```

Here the root Build receives two arguments, `--renderer` and `vulkan`.
Only the program receives `--fullscreen`. Each Build argument is one
NUL-free UTF-8 byte slice. Preserve order, duplicates, spaces, empty strings
and option-looking tokens verbatim. There is no program name in this list.
An absent or empty section supplies an empty list.

The root Build receives `builder.arguments` as an immutable slice of
immutable byte slices backed for the activation. These inputs participate
in Build evaluation identity, including argument boundaries. They grant no
authority. No Build option grants a service, selects a target or forwards
itself to the program. Dependency Builds and successor entries start with an empty list.
The caller may pass slices to ordinary helpers. The list itself is absent
from the published plan.

The optional shared [argument library](../../../source/library/core/process/arguments.omg)
accepts the same slice shape from any caller. Named queries take the name
without dashes and recognize exact, case-sensitive `--name value` and
`--name=value` options. A bare boolean flag means true. Explicit boolean
values are `true` or `false`. Unsigned numbers use nonempty decimal digits.
Queries distinguish absence, duplicate names and invalid values, and report
numeric overflow separately. No automatic coercion, fallback or trap
occurs. Authored code chooses its own defaults and handles failures.

## Local Build inputs

A project selects additional packages in Build source; see [packages available to the initial Build](../packages/staged_inputs.md#packages-available-to-the-initial-build).

By default, a local Build can read its entry and the package-local source files admitted to compile it. To capture a package asset alongside source, list it explicitly in the invocation inventory—for example, a Build entry with one helper and a lookup table:

```text
omega build --build-input build.omg --build-input helper.omg --build-input table.txt build.omg
```

Each `--build-input` names a required file or subtree; `--optional-build-input` records whether that path exists. Any explicit inventory must list every required source file. Without an explicit list, the compiler captures the local package snapshot under package capture limits. A dependency receives its sealed package snapshot unless its caller supplies another filesystem view. See [Build source capture](scoped_execution.md#snapshot-and-staging-protocol) and [local package capture](../packages/sources.md#local-source-capture).

## Initial Build directory mappings

On both `omega build` and `omega run`, the repeatable flags `--build-directories-readonly` and `--build-directories-readwrite` expose extra live directories to the initial Build's filesystem provider. Each flag takes one `host-directory::/guest-directory` mapping with the same path, confinement, on-demand access, and read/write rules as [runtime directory mappings](#runtime-directory-mappings). The caller supplies the backing before the Build runs, within its own authority. By default the initial Build sees only its read-only captured package inputs and private, bounded writable scratch; it sees a live view of the caller's working directory only when the caller maps it explicitly. The same rules apply when a Build prepares a Product for `omega run`.

```sh
omega run \
  --build-directories-readonly ./grammar::/grammar \
  --run-directories-readonly ./documents::/input \
  build.omg
```

Here `use helper.omg` in `build.omg` resolves from the captured package before entry. The running Build can open `/grammar/sql.txt` as data, while source capture, import lookup, and package registrations stay unchanged. The resulting parser reads `/input` through its separate Product grant. Dependencies and successors receive extra directories only through explicit [delegation](scoped_execution.md#supplying-a-filesystem-to-a-child-build); a successor can also use an explicitly chosen [package root](declarations.md#successor-package-and-directories).

A writable mapping lets Build code write ordinary files. The driver publishes the selected Product to the caller-chosen output directory (defaulting to `build/` beside the input root). Publishing the binary needs no writable Build directory mapping, and mapping a guest path such as `/out` never redirects artifact publication.

## Runtime directory mappings

For both `omega run program.omg` and `omega run program.psi`, the default Product filesystem maps the caller's working directory read/write at guest `/`, regardless of where the input file lives. Running `omega run /tools/formatter.psi` from `/work/report` lets the formatter read and edit files under `/work/report`.

Passing any explicit run directory mapping replaces that default mount. For instance, `--run-directories-readonly ./docs::/input` gives the Product a read-only view of `./docs` at `/input` and hides the rest of the working directory. Each repeatable option takes one `host-directory::/guest-directory` mapping; the host path may be absolute or relative to the caller's working directory, and the guest sees the right-hand path.

```sh
omega run \
  --run-directories-readonly ./documents::/input \
  --run-directories-readwrite ./results::/out \
  parser.omg
```

Here the parser opens `/input/query.txt` using the guest path written in source. The first mapping allows reading that file and listing `/input`; the second also allows creating, editing, renaming, and deleting files under `/out`, subject to host permissions and the program's admitted operations. The host filesystem governs disk space and entry limits on writable mappings, even during contained runs; Omega adds no per-run disk quota.

A run can combine mappings with different access modes. Live networking and program launch stay off by default and require explicit Product grants from the caller. Pass `--run-allow ProgramLaunch` to authorize `ProgramLauncher` for the runtime Product on both `omega run program.omg` and `omega run program.psi`. Once granted, the runtime Product can launch native executables inside its mapped Product directories under direct-launch confinement (no shell parsing, no `PATH` lookup, cleared environment, and bounded wall-time timeouts controlled by the Omega program itself; [Program launch](program_launch.md#runtime-product-launches)). Build and runtime grants stay strictly isolated: `--run-allow ProgramLaunch` applies only to the runtime Product and never to `build.omg`, and a Build's `--allow ProgramLaunch` ceiling never carries over into the runtime Product.

The driver attaches run mappings only when the Product enters the interpreter; a preparing Build, its dependencies, and its successors receive no access from them. All reads and writes stay confined to the granted roots, even across symlinks and concurrent path changes, and a missing file in a mapped directory never falls through to a wider host filesystem.

Mapped files open on demand without preloading into RAM. A fresh open can see host-side edits even in a read-only mount, and permitted writes update the host directory immediately. Compilation still uses the captured source bytes even if a later runtime read sees modified files ([Local Build inputs](#local-build-inputs)).

The driver validates mappings before entry and rejects any invalid or unenforceable mapping up front. At runtime, each Build or Product resolves filesystem calls against its own view: accessing paths outside that view (including via symlinks) or writing to a read-only mount returns the filesystem API's normal error so the program can handle it. Computed paths need no whole-program precheck.

## Interpreted program arguments

The ordered values after `--` form the interpreted program’s UTF-8 argument
list. For example, `omega run editor.omg -- "notes draft.txt" ""` supplies
`["notes draft.txt", ""]`. Omitting the final `""` supplies only the pathname.
The first forwarded argument has index zero. The driver preserves argument
boundaries supplied by its launcher and validates the whole list before guest
entry. An unpaired Windows surrogate or invalid Unix UTF-8 produces a
diagnostic identifying the offending index. A native program name is separate
from the forwarded list. See [hosted argument boundaries and encoding](program_launch.md#hosted-argument-boundaries-and-encoding).

## Build-first entry selection

`omega build <file>` and `omega run <file>` start from the file the caller names using the same first-stage rule in the core package. `omega build` checks the product and publishes its declared outputs. `omega run` lowers the selected Product to Psi and [interprets its entry](embedding.md#standalone-interpretation). Only an executable Product requires a program entry. Registered test groups are opt-in with `--tests` or, for native/Psi comparison, `--compare-tests`. These modes accept the same [exact group and tag selectors](testing.md#selecting-registered-groups).

1. For a [named profile](#build-profiles), select its declared Build entry. Otherwise look for a free `machine build` in the named file. If one exists, bind it as the [build entry](declarations.md#project-role) (even if the file also declares `machine main`) and run it after stage checks. An invalid or ambiguous build entry fails the command.
2. Otherwise, use core's default Build configuration and bind `machine main` in that file as the product entry, checked under the [target entry contract](entry_roots.md). A missing or invalid `main` fails the command.

Neighboring files do not affect selection, though after a failure the CLI may suggest naming a neighboring `build.omg`. Any build filename follows the same rules.

Each build stage starts with its own service backings already installed. Its plan selects inputs, providers, and the exact entry for the next stage within its grants, and the driver follows that entry's reflection identity directly. For example, a `build` in `release.omg` can select `main` in `release.omg` as its product. The build-first lookup happens only once; selecting the same file with a different entry is valid, while any plan that depends directly or indirectly on its own active stage forms a cycle and rejects.

Before running a stage's entry, the compiler checks the entire source file against the inputs available to that stage. If `build` generates a type `Schema` and a `main` in the same file uses it, checking the build stage fails at that use of `Schema`. Put the handwritten Product entry in a separate file so it can import the generated type once both belong to the [Product source view](execution.md#generated-source-boundary).

## Public Psi naming

**Psi** is the public name for the portable IR, artifact, and interpreted execution product. Use it in commands, help text, reports, and user-facing docs; `psi inspect` does not expose internal stage names.

`Terminal Psi` names only the internal compiler stage and its representation—use it when distinguishing that stage from checked or lowered trees, and in internal contracts, crate paths, and representation identifiers, not as the public artifact name. Source-language terminal transfers and outcomes are unrelated and keep their ordinary meaning.

Pass `omega run --psi-work-budget <positive-u64>` to bound the interpreter's work, and pass `--target` to pick the [target environment for interpretation](embedding.md#standalone-interpretation).

## Source rewriting

`omega source rewrite <ExactRule>... [--target <name>] [--check] <root.omg>` applies only the exact named rules (at least one required) and rejects unknown names. Omega has no implicit style tiers, automatic rule bundles, or silent rewrites during compilation. The rule registry defines each rule's applicability and preservation argument—rechecking alone proves validity, not behavioral equivalence.

Registered exact rules:

- `redundant-call-markers`: covers `suspends`/`suspends?` and `blocks`/`blocks?` call-site acknowledgements under the [acknowledgement contract](../language/effects.md#call-site-acknowledgements) and deletes a marker only when its axis is absent from that occurrence's checked envelope. Generic bodies use their callback upper bounds, so a currently synchronous instantiation never strips a marker the generic needs; unknown selections keep conservative requirements. The rewrite preserves the other marker, call syntax, obligations, and runtime behavior.
- `redundant-terminates`: removes unnecessary `terminates?` clauses on private checked machine bodies when the body is acyclic (no CFG or call-graph cycle, no assembly body, and no unresolved termination premises) and every callee and callback binder guarantees termination.
- `redundant-effect-clauses`: removes unnecessary `?` opt-out clauses (`crashes?`, `blocks?`, `suspends?`) on private checked machine bodies when the checked envelope proves that axis or crash cause cannot occur. Bare guaranteed clauses (`crashes`, `blocks`, `suspends`) and `reaches` ceilings are never stripped.
- `redundant-invokes`: removes unnecessary `invokes <handler>` clauses on private checked machine bodies when `<handler>` is never synchronously invoked on any path.

All machine-clause rules apply strictly to private checked bodies (`!public`, non-`boundary`, non-`asm`, non-conformance, body present) within the requested writable source root—never public exports, trait requirements, conformances, or dependency stores.

Analysis uses the source's declared checking context and required selections, not an optimizer's guess or one convenient run. Edits stay within the requested writable source set—never dependency stores. The rewriter tracks exact source versions and token spans, preserves comments and untouched text, rejects ambiguous or conflicting edits, and checks for intervening file changes before committing so it never overwrites concurrent edits.

The rewriter builds the full edited source set in staging and rechecks it before modifying any original file; failed analysis or rechecking writes nothing. Validated edits commit as one logical transaction: success updates every planned file, and any reported write failure restores the originals. Interrupted writes need durable recovery (not a string of per-file renames called atomic), and recovery must finish or roll back before another rewrite can succeed. External readers may still observe intermediate file replacements.

With `--check`, the command reports proposed edits without writing files, exiting 0 when no edits are needed and nonzero for CI when edits are available; analysis and recheck failures stay distinct from edit-needed status. Without `--check`, it reports applied edits after rechecking and commit. The rule emits no default compiler warning and does not make permitted redundant markers invalid.

## Checker conformance

`omega --check --floor-only <root.omg>` restricts automatic proof discharge to the [required automatic discharge](../proofs/contracts.md#required-automatic-discharge) and the [first synchronization floor](../language/concurrency.md#first-required-automatic-floor). Cited lemmas, branches, and contracts work normally. Any obligation that ordinary checking proves only with automation above the floor is reported with its location, letting projects verify portability across conforming checkers. This flag never changes program semantics and is not a Build setting.

<a id="independent-stage-validators"></a>

## Independent stage validators

`--validator <ExactName>` runs a named stage-output check inside this compilation; repeat it to run multiple validators. `--every-validator` enumerates the compiler's deterministic validator registry and runs every applicable validator; it is a quantifier, not a curated assurance profile. Combining `--every-validator` with explicit `--validator` flags runs each validator at most once, while every explicit flag still requires applicability.

Validators add checking work only—they never alter semantics, grant compiler authority, trigger extra stages, emit native artifacts under `--check`, relax admission, or replace required source and boundary checks. Unknown names reject. Naming a validator whose stage is not produced or whose target or product requirements are missing fails the invocation, even alongside `--every-validator`.

For the enumerated set, the compile report lists which validators ran and which were inapplicable with reasons, recording exact names, target/stage, and pass/fail rows (`--report-file` keeps these rows). A skipped or inapplicable validator never reports as passed. Because registry updates can change the enumerated set, reports also record compiler identity and the actual roster. Any validator failure fails the command while keeping compiler invariant failures distinct from invalid source and unavailable checks.

`--verify` keeps its separate role: with `--check`, it withholds retained package trust acceptance and re-verifies against pinned sources rather than running stage validators. Default compilation enforces verification at its own stage boundaries; full source-to-executable correspondence requires separate justification.

`TargetOperationCorrespondence` checks the target execution plan against the optimized abstract operations.

`FixedFrameCorrespondence` checks final fixed-frame output against its original allocation, instruction encoding, and baseline layout, retaining those inputs for the audit. Default compilation already enforces encoding, frame, exit, and machine-state rules during realization; independent checks on the final executable image live in [backend tests](machine_state_evidence.md#final-artifact-validation-placement) outside the validator registry.

## Required acceptance

Missing markers and illegal positions must reject; permitted redundant markers add no effect or continuation. Successful rewrites preserve execution, contract acceptance, comments, and concurrent-edit safety. Source cleanup, marker admission, and validator tooling are separate implementations and none substitutes for another.
