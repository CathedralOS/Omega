# Compiler storage

A build keeps all compiler working state in memory and leaves none on disk for later builds. The filesystem holds only explicit state: acquired sources, `omega.lock`, pending review transactions, requested outputs, and explicitly published artifacts. A stale, damaged, or unwritable cache directory can never affect a build, and users never need to clear a cache to get predictable results.

## The rule

Named decision: `no-implicit-compiler-storage`, ratified 2026-11-14. It closes the owner question `native-cache-producer-authorization` by retiring the native component cache rather than deciding who may write to it.

Compiler memoization and intermediate reuse live in memory for a single build invocation, covering its dependencies, Build execution, and target work. A long-running compiler process or daemon does not extend this lifetime: every invocation starts with fresh working state and never reads prior cache contents to recover intermediates. Explicit inputs, published artifacts, and recovery transactions keep their own lifecycles below.

A build never creates or consults an implicit disk-backed compiler cache—per-user, per-project, or local to the invocation. This bans caching compiled native components, package review results, source-derived metadata, Build execution results, and proof-search results. Reaffirmed 2026-12-03: the compiler keeps no cross-invocation dependency checking cache for `packages update` and ships no pre-checked results for bundled packages such as `system` ([bundled packages](../packages/toolchain.md#selecting-a-bundled-package)). Explicit reuse across invocations belongs to programmable staged Builds under [staged package inputs](../packages/staged_inputs.md) and staged reach admission, not implicit compiler storage.

Within one invocation, identical compilation requests still share work under the [reuse rules](scoped_execution.md#execution-contexts-and-reuse). Requests that differ in any relevant input or context—such as Build versus Product purpose, target, configuration, or provider selection—never merge simply because they select the same dependency. This rule leaves the choice between whole-package and per-machine compilation open.

Temporary files require a concrete implementation need. They live in invocation-owned scratch space separate from requested outputs and are deleted on normal exit and handled failure. Anything left behind after a crash is safe to delete and is never read by a later build.

## What is unchanged

| Kept on disk | Governed by |
| --- | --- |
| Acquired dependency sources and their offline copies | [Source selection](../packages/sources.md) and [resolver security](../packages/resolver_security.md) |
| `omega.lock` and lock acceptance, including skipping package review when the lock matches | [Acceptance](../packages/acceptance.md#ordinary-compilation) |
| Pending review and publication transactions, recovered after interruption and never deleted as disposable state | [Review transaction](../packages/acceptance.md#review-transaction) |
| Requested outputs and explicitly published products | [Component publication](component_publication.md) |
| Distribution and selection of bundled and fetched libraries | [Toolchain](../packages/toolchain.md) and [package sources](../packages/sources.md) |

An explicitly published artifact is a deliberate output and a later declared input, not hidden state discovered by path. Later builds consume it only under [receiving-host admission](../terminal-psi/product.md#publication-and-separate-consumption); its byte digest never authorizes its producer. Removing implicit caches closes one side channel without replacing that admission boundary.

## Why

Persistent compiler caches bring ownership, cleanup, invalidation, and recovery hazards. Stale or corrupt entries silently alter builds the user believes are clean, often without the user knowing the cache exists. Authorizing cache writers would make the cache trustworthy, not desirable. The trade-off is repeated work across builds—measure that cost directly rather than reintroducing implicit storage.
