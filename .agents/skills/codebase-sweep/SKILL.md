---
name: codebase-sweep
disable-model-invocation: true
description: Use only when the user explicitly requests codebase-sweep. Run a whole-repo static sweep for dead public APIs, unconstructed enum variants, always-None fields, stale lint allows, and backward-compatibility shims, then remove or wire them in dependency-ordered lane batches.
---

# Codebase Sweep

Find and eliminate dead public APIs, unconstructed enum variants, always-`None`
fields, stale lint suppressions, and pre-alpha backward-compatibility shims
across the repository in high-throughput, dependency-ordered batches. Apply
[AGENTS.md](../../../AGENTS.md) rules for worktrees, `mbx`, formatting,
ratchets, and landing.

Because Rust library crates do not emit `dead_code` warnings for `pub` items,
retired helpers, types, fields, and enum variants accumulate silently across
crate boundaries. Scanning once and batching removals by dependency layer
avoids repeated downstream recompiles and CI round-trips.

## 1. Sync and run the whole-repo deep scan

In a clean worktree synced to latest `origin/main`, run the bundled scanner:

```bash
omega build --build-dir build/deep_scan .agents/skills/codebase-sweep/scripts/deep_scan/build.omg < /dev/null
build/deep_scan/omega-program < /dev/null
```

Optional filters:
- `--subsystem <name>` (e.g. `source-to-psi`, `psi`, `interpreter`, `psi-to-code`, `build`, `packages`, `foundation`, `cli`) to list every finding in one subsystem without truncation.
- `--all` to print all findings across every subsystem.

The scanner reads only `git ls-files` under `source-rust/` (never touching
`target/` or `.agents/worktree/`) and reports:
- **Zero-caller `pub fn`s** (excluding trait-impl methods and `#[cfg(test)]`).
- **Zero-reference `pub const` / `pub static` / `pub struct` / `pub enum` / `pub type`**.
- **Unconstructed `pub enum` variants** and **degenerate single-variant `pub enum`s**.
- **Always-`None` `Option<...>` struct fields** (never initialized to `Some` or mutated).
- **Production `#[allow(dead_code)]` / `#[allow(unused_*)]`** outside `#[cfg(test)]` and platform-gated `#[cfg_attr(not(target_os = ...))]`.

Also check `source/library/` and `source-rust/` for explicit backward-compat
wrappers (`git grep -in 'backward\|compat\|legacy'`), and check
`OWNER_CODE_CONCERNS.md` for structural cleanups.

## 2. Triage before deleting

Never delete blindly. For every candidate group, classify it into one of four
buckets:

1. **Delete**: Genuinely unused, unconstructed, always-`None`, or a pre-alpha
   backward-compatibility shim with no spec requirement.
2. **Wire instead of delete**: An actual spec feature or validation check that
   was built and left unwired — connect it to its owner and add a test.
3. **Preserve (active WIP / awaiting integration)**: Check `./target/release/xtask claims status`,
   recent `origin/main` commits, and open PRs (`gh pr list`) before deleting.
   Leave files under active migration (such as `side_table.rs`) and anything
   referenced by open PRs or `work/*` branches alone.
4. **Preserve (intentional contract)**:
   - Wire-encoded enums or extensible spec vocabularies documented in `encoding.md` or `wiki/spec/`.
   - ISA/opcode constant tables (e.g., Wasm/x86/ARM64 opcode definitions).
   - Independent stage validators (never merge a validator with its producer).
   - Fail-closed rejections of retired syntax or old wire markers (these actively reject invalid input; they are not backward-compat acceptance).
   - Platform-gated stubs (`#[cfg(not(unix))]`, `#[cfg_attr(not(target_os = ...))]`).
   - Anything the user explicitly asked to keep (such as `__recycling/mark3/`).

## 3. Batch by dependency layer and lane

Group verified edits into **one clean PR per subsystem/lane** rather than
micro-PRs, so low-level representation crates (`syntax-trees`, `typed-trees`,
`terminal-psi`, `psi-to-code` representations) are recompiled and tested once
per layer:

1. **`psi` (source-to-psi)**: AST representations + Stages 00–07.
2. **`psi` (portable IR & interpreter)**: `psi/` + `interpreter/`.
3. **`omega` / `backend`**: `psi-to-code/` representations and pipeline stages.
4. **`compiler` / `tooling`**: `source-rust/subsystems/compiler/foundation/` and `source-rust/foundation/`.
5. **`build` / `packages` / `cli`**: `build/`, `package-manager/`, `application/`.
6. **`library`**: Bundled `source/library/` backward-compat shims and their test updates.

## 4. Apply, cascade, verify, and land each batch

1. Apply all verified removals/wiring in the batch before building.
2. Format touched Rust files (`git diff --name-only -- '*.rs' | xargs rustfmt --edition 2024`) and any touched `.omg` files (`omega source format <path>...`).
3. Run Clippy on the affected crates and their immediate downstream consumers:
   ```bash
   mbx clippy -p <crate1> -p <crate2> --all-targets -- -D warnings < /dev/null
   ```
   **Use Clippy's cascade**: removing dead `pub` entry points causes `rustc` to
   immediately flag newly dead private helpers, structs, fields, and imports.
   Delete those in the same batch until Clippy is zero-warning clean.
4. Run focused tests on the touched crates, `./target/release/xtask fmt --check --base origin/main`,
   and `./target/release/xtask check-rules --base origin/main --title "<lane>: <subject>" --body-file <path>`.
5. Push to `work/<lane>-<topic>`, open the PR, watch required `admission`
   (`sleep 5 && gh pr checks <N> --required --watch`), and squash-merge.
6. Sync the worktree to latest `origin/main` before starting the next batch,
   and release the worktree when finished.
