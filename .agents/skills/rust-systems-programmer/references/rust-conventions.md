# Rust coding and verification conventions

Apply these preferences within [AGENTS.md](../../../../AGENTS.md) and its [repository conventions](../../../../AGENTS.md#conventions-and-workflow); those contracts take precedence.

## Name the domain, not the mechanics

- Use coherent, specific names for variables, parameters, fields, closures, and functions. No `i`, `idx`, or bare `index`; use `region_index`, `sample_index`, or `command_index`. Avoid single-letter variables and cryptic shorthand (`arr`, `dst`, `rem`, `val`, `cur`, `lim`, `buf`, `ptr`, `cnt`, `tmp`, `op`) in favor of full domain names.
- Replace vague `data`, `temp`, and `flag` with what the value represents: `encoded_bytes`, `previous_sample`, `should_cancel`. Carry domain names through destructuring and match arms.
- Distinguish addresses, offsets, byte counts, element counts, and capacities in names. Avoid exchanging them through ambiguous arguments.
- Use `new` for construction, `get_<property>` for ordinary getters, `set_<property>` for mutation, and action names for work. Use predicates such as `is_empty`, `has_permission`, and `should_cancel`. Preserve a destination's established accessor style rather than creating competing APIs.
- Use descriptive generic names such as `RefreshRegion`, `Element`, or `Error` rather than single-letter type parameters (`T`, `U`, `E`) so each role is clear.

## Organize around responsibilities

Name files for the responsibility a reader is looking for. Keep related types,
errors, and their operations together when they form one coherent unit; a type
does not automatically need its own file. Separate independent responsibilities,
not declarations merely because they have different names.

Organize folders so a reader can follow a domain to its owned operations: each
descent should narrow the responsibility, not reveal another generic forwarding
layer. Cohesive operations may be meaningful siblings; do not add a directory
and `mod.rs` stub merely to manufacture another level. Use suffixes such as
`_request`, `_response`, `_error`, and `_provider` where those roles actually
exist. Module roots may own cohesive behavior. Neither file length nor directory
depth is a quota; split where responsibilities diverge, not to meet a size target.

Give an operation-owning library an obvious, domain-named starting file beside
its Rust wiring when that improves discovery: for example, `package_manager.rs`
should contain the command lifecycle, not forward to a hidden coordinator.
`lib.rs` and `mod.rs` identify Rust module structure, not the domain; a generic
`operations/` or `commands/` directory is not automatically a discoverable
entrance. Re-exports and README maps help, but cannot replace visible behavior.
For a representation or utility crate, the principal data structure or cohesive
operations may already be the right entrance; do not invent a dispatcher.

Review navigation from the file tree: can a reader choose a likely starting
file, learn the owner's job from its body, and follow its calls into progressively
narrower responsibilities without repository-wide search? Keep real dispatch,
sequencing and result handling there. Move subordinate mechanisms beneath their
owner, not into a flat crowd of competing entrances. This is a readability test,
not a mandatory filename, folder template, extra facade, or file-count rule.

Before reorganizing variant entrypoints, distinguish configuration defaults from
destination ownership: creating an arena and appending another source are not
interchangeable operations. Compatibility adapters may preserve public callers,
but must lead to one visible execution owner; moving wrappers or renaming a
dispatcher alone does not improve the subordinate flow. Compare duplicated
dispatch loops before separating them into folders. Share identical sequencing
where appropriate, keeping distinct stopping rules, diagnostic precedence, and
result publication explicit and covered by tests.

Apply the same review at the crate root: a coordinator-named directory containing
all domains can conceal the architecture even when its children are organized.
Expose peer responsibilities and move shared work out of consumer-owned modules;
follow the [canonical ownership rule](../../../../omega-rust/pipeline.md#discoverability-architecture),
not a mechanical flattening or a directory tree copied from the call stack.

Prefer explicit imports for project types; grouping related standard-library or external imports is fine. Follow local formatting, remove unused imports, and do not churn existing imports solely for style. Do not add empty `impl` blocks or pass-through helpers with no responsibility.

## Keep policy above mechanisms

Shared models describe the domain; computation operates on those models; platform adapters perform I/O; application services coordinate them; frontends translate user actions and display results. Fit these responsibilities into existing modules or crates rather than creating a crate for each layer.

- Keep reusable computation usable with caller-owned inputs. A byte-processing function should not require a process handle, application singleton, or UI state merely to run.
- Keep application startup, argument routing, and subsystem dispatch visible in
  `main.rs`. Delegate domain work to its real owner; do not hide the orchestration
  in a generic `command.rs`, `entry.rs`, or `driver.rs` forwarding layer just to
  shorten the entrypoint. For a single-shot CLI such as Omega, parse arguments
  into a typed invocation once, then dispatch to compilation, execution, package,
  or inspection operations; execution should not rediscover the command from raw
  arguments. This does not move an interactive command loop into `main.rs`:
  Squalr's `squalr-cli/src/main.rs` selects the mode, initializes the engine, and
  starts the chosen interface; `cli.rs` owns the loop and its command handling.
  Validation shared by multiple entry points belongs in their common execution
  path.
- Where commands already exist, use typed request and response models, explicit enum dispatch, and existing conversions. Keep serialization models separate from platform handles and executor state. Add derives only when required by their consumers.
- Introduce traits at actual substitution boundaries, such as native backends or external I/O. Do not create an interface for every struct.
- Select OS implementations at the module boundary with `cfg`; callers use the shared contract. Update every supported implementation when changing that contract, including explicit unsupported-operation handling. Keep platform dependencies target-scoped.

Apply the entrypoint principle to application coordinators too: a reader should
see preparation, iteration or dispatch, domain operations, and result handling
in execution order. Helpers should own an operation or invariant, not merely
hide the next section behind a finalizer callback or forwarding chain. Name each
operation for what it actually produces; a check is not Terminal publication. Product owners assemble their results and evidence;
they should not call back into the coordinator to finish their own work.

When API variants differ only in configuration or available inputs, prefer one
request with explicit data over multiplying `with_*` execution paths. Preserve
real differences in authority, required inputs, and recovery through precise
types. This is not a one-function or one-loop rule: separate passes, callbacks,
and executor wrappers remain useful when they serve an actual dependency or
substitution boundary. Judge the readable lifecycle, not the line count.

## Make ownership and failure visible

Borrow inputs when the operation does not retain them. Prefer `&[Element]`, `&str`, and `&mut [Element]` when only their contents matter. Return owned results when ownership transfers. Keep invariant-bearing state private; plain request/response records may expose fields.

Use early returns, `let ... else`, and explicit `match` arms to keep success paths readable. Short iterator chains are useful; use a named intermediate or loop when a chain hides state changes or failure handling.

Return `Result` for failure. Use `Option` for legitimate absence where the domain needs it; Omega handles already encode absence as zero, so do not wrap them just to indicate a missing value. Use the destination's error convention; prefer domain error variants with actionable context when callers must distinguish failures. Use `thiserror` if already available, otherwise use existing errors or standard error traits. Do not add `anyhow` or erase typed library errors just to shorten signatures.

No `unwrap()`, `expect()`, `panic!()`, or `unreachable!()` in production error paths. Logging and returning is appropriate only at a boundary that owns recovery; never turn a failed operation into apparent success. Handle lock acquisition failures explicitly. Assertions and descriptive `expect` messages are appropriate in tests; debug assertions can document internal invariants, but cannot replace input validation.

For external offsets, sizes, and counts, validate bounds and conversions before indexing, allocating, or doing pointer arithmetic. Use checked arithmetic when overflow is an error. Use saturation only when clamping is the intended domain behavior.

## Keep synchronization and unsafe code local

Choose ownership before synchronization. Use `Arc` only for shared ownership and a lock only for shared mutation; `Arc<RwLock<State>>` is an option, not a default wrapper. Reuse the project's channels and runtime. Use `OnceLock` for required one-time initialization when the supported Rust version permits it, not as a reason to introduce global state.

Keep critical sections small. Release guards before blocking sends, callbacks, I/O, or awaiting when the operation can safely run outside the lock; preserve the operation's consistency requirements. Choose atomic ordering for the actual synchronization contract, not by copying a progress counter elsewhere.

Wrap owned OS resources in RAII guards with `Drop` so early returns release them. Keep unsafe operations in narrow platform or kernel boundaries. Document the concrete safety argument: valid range, alignment, initialization, lifetime, and aliasing as applicable. Do not copy undocumented unsafe code merely because an existing implementation uses it.

## Format and document for the reader

Use Omega's rustfmt configuration and pinned toolchain; source-study formatting does not establish repository policy.

Write rustdoc for public contracts and non-obvious functions. Follow
[Explain the change](../../../../AGENTS.md#explain-the-change): start with the
operation's purpose for its caller, then add the units, ownership, errors,
boundary semantics and safety requirements needed to use it correctly. Comments
explain intent or constraints and end with a period. Avoid narrating assignments
or adding documentation that only repeats a name.

For example, this pure operation keeps domain names, borrows its input, and makes invalid ranges explicit:

```rust
/// Borrows the requested byte range, returning None if the range overflows or exceeds the buffer.
pub fn get_region_bytes(
    buffer_bytes: &[u8],
    region_offset: usize,
    region_byte_count: usize,
) -> Option<&[u8]> {
    let region_end = region_offset.checked_add(region_byte_count)?;
    buffer_bytes.get(region_offset..region_end)
}

#[cfg(test)]
mod tests {
    use super::get_region_bytes;

    #[test]
    fn region_bytes_respects_bounds_and_overflow() {
        let buffer_bytes = [10, 20, 30];
        assert_eq!(get_region_bytes(&buffer_bytes, 1, 2), Some(&buffer_bytes[1..3]));
        assert_eq!(get_region_bytes(&buffer_bytes, 3, 0), Some(&buffer_bytes[3..3]));
        assert_eq!(get_region_bytes(&buffer_bytes, 2, 2), None);
        assert_eq!(get_region_bytes(&buffer_bytes, usize::MAX, 2), None);
    }
}
```

## Verify the changed contract

Test reusable logic near its implementation using `#[cfg(test)]`, and test command/adapter integration through the destination's existing test harness. Prefer deterministic input buffers or mocked I/O over live processes for library tests. Test frontend behavior when the change concerns that frontend; command tests alone do not establish UI behavior.

Place inline test modules after all production items in their enclosing module, including helper functions. This keeps tests beside their owner without triggering Clippy's `items_after_test_module` check.

Cover the changed success path and relevant failure or boundary cases. When changing scheduling or result collection, test deliberately reordered completions with explicit synchronization, preserving result identity/order, complete result delivery, and the existing error or panic propagation contract; do not rely on timing sleeps. For a bug fix, leave a regression test that fails on the original behavior. If a test cannot run, state the limitation and what would enable it; never substitute an empty passing test for evidence.

Remove newly unused imports and dead helpers, run formatting and relevant tests/checks using the destination's toolchain, and inspect the diff. Report what was actually verified and any untested platform or runtime behavior. Follow the destination's rules for task notes and commits; this skill does not impose Squalr's session workflow on another repository.

For performance reviews, separate observed source facts, inferred costs, and measured results. A documented tuning override is not a correctness bug merely because it bypasses a default cap; preserve its semantics and propose measurements before changing policy. Recommend the smallest contract-preserving change only when the evidence supports it; a justified no-change decision is valid. Give the source anchors, required regression check, and measurement that would decide between alternatives. Do not rewrite code or invent a speedup merely to demonstrate this skill. For implementation requests, carry justified changes through focused verification instead of stopping at a review.
