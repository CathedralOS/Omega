# Compiler storage

A build keeps compiler working state in memory. An explicitly published Psi artifact can carry verified proof evidence for a later build. The filesystem holds only explicit state: acquired sources, `omega.lock`, pending review transactions, requested outputs, and explicitly published artifacts. A stale, damaged, or unwritable cache directory can never affect a build, and users never need to clear a cache to get predictable results.

## The rule

Compiler memoization and intermediate reuse live in memory for a single build invocation, covering its dependencies, Build execution, and target work. A long-running compiler process or daemon does not extend this lifetime: every invocation starts with fresh working state and never reads prior cache contents to recover intermediates. Explicit inputs, published artifacts, and recovery transactions keep their own lifecycles below.

A build never creates or consults an implicit disk-backed compiler cache—per-user, per-project, or local to the invocation. This bans caching compiled native components, package review results, source-derived metadata, Build execution results, and proof-search results. The compiler keeps no cross-invocation dependency checking cache for `packages update` and ships no pre-checked results for bundled packages such as `system` ([bundled packages](../packages/toolchain.md#selecting-a-bundled-package)). Explicit reuse across invocations belongs to programmable staged Builds under [staged package inputs](../packages/staged_inputs.md) and staged reach admission, and to the explicit Psi proof ledger below.

Within one invocation, identical compilation requests still share work under the [reuse rules](scoped_execution.md#execution-contexts-and-reuse). Requests that differ in any relevant input or context—such as Build versus Product purpose, target, configuration, or provider selection—never merge simply because they select the same dependency. This rule leaves the choice between whole-package and per-machine compilation open.

Temporary files require a concrete implementation need. They live in invocation-owned scratch space separate from requested outputs and are deleted on normal exit and handled failure. Anything left behind after a crash is safe to delete and is never read by a later build.

## Modular proof reuse

By default, `--emit-psi` appends a Section 6 proof ledger to the checked
program. It may read that exact output as a prior product. With
[`--omit-proof-certificates`](command_line.md#command-vocabulary), skip
that prior and omit the ledger. In-memory scripts may likewise keep only
the checked program. Both modes enforce the same source obligations and
preserve Section 4 publication evidence. Both also preserve any
[named mathematical exports](../terminal-psi/product.md#named-mathematical-exports).
An independent receiver can check those definitions without Section 6.
Such a check grants no machine reuse or native proof verification.

If a saved program lacks Section 6, certificate verification (including
native proof verification) must fail and Tier 6A must reuse zero machines
from it. Host trust, Section 4 evidence and a matching program identity
cannot supply the missing certificates. A compiler with source available
may instead check the source afresh.

An ordinary source check needs no prior product and writes no
proof state. Never search for a prior by project, machine name or digest.
This rule forbids implicit `.cache` directories, databases and temporary
proof sidecars, including files under `$TEMP`.

The [wire format](../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#modular-proof-ledger)
binds the complete artifact and ledger with BLAKE3. Require the current
compiler binary identity, declaration digest, proof policy and exact machine
roster. Missing, damaged, unsupported or mismatched input requires a full
recheck with zero reused machines. Verification and floor-only checks always
start fresh. A prior product cannot authorize its own producer. Check each
candidate certificate against the current goal, live dominating premises and
proof kernel. Recompute structural, lifetime and ownership judgments.
Unavailable evidence must go through the ordinary checker.

A body change invalidates that machine and transitive body readers.
A contract, signature or published write-frame change also invalidates its
direct ABI callers. An unchanged caller interface stops ABI propagation.
Within one invocation the checker can move compact accepted results from
the unoptimized check into the optimized check after validating the change
set and current analysis inputs. Discard search trees after sealing. Neither
kind of reuse can establish a changed obligation.

## What is unchanged

| Kept on disk | Governed by |
| --- | --- |
| Acquired dependency sources and their offline copies | [Source selection](../packages/sources.md) and [resolver security](../packages/resolver_security.md) |
| `omega.lock` and lock acceptance, including skipping package review when the lock matches | [Acceptance](../packages/acceptance.md#ordinary-compilation) |
| Pending review and publication transactions, recovered after interruption and never deleted as disposable state | [Review transaction](../packages/acceptance.md#review-transaction) |
| Requested outputs and explicitly published products | [Component publication](component_publication.md) |
| Distribution and selection of bundled and fetched libraries | [Toolchain](../packages/toolchain.md) and [package sources](../packages/sources.md) |

An explicitly published artifact is a deliberate output and a later declared input, not hidden state discovered by path. Later builds consume it only under [receiving-host admission](../terminal-psi/product.md#publication-and-separate-consumption); its byte digest never authorizes its producer. The absence of implicit caches closes one side channel without replacing that admission boundary.

## Why

Persistent compiler caches bring ownership, cleanup, invalidation, and recovery hazards. Stale or corrupt entries silently alter builds the user believes are clean, often without the user knowing the cache exists. Authorizing cache writers would make the cache trustworthy, not desirable. The trade-off is repeated work across builds rather than implicit storage.
