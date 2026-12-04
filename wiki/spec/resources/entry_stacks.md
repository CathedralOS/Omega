# External-entry stack composition

[Body WCSU](storage.md#stack-demand-and-backing) excludes architectural arrival
and adapter storage. [External-root admission](../build/external_roots.md)
joins those demands under the selected boundary plan and installed facts.

## Domains and epochs

`EntryStack` selects body execution disposition, not the full entry storage
history. `EntryStackRealization` records a finite complete set of admissible
arrival contexts, each with a finite ordered epoch sequence:

| Epoch field | Meaning |
| --- | --- |
| Stage | `Enter`, exactly one `Body`, or `Exit`. |
| Active domain | Stack domain used during that interval. |
| Occupancy by domain | Storage still live on each domain, including inactive ones. |
| Nesting allowance | Nested occurrences permitted during that interval. |

An epoch spans the maximal interval with constant active domain and nesting
allowance. A hardware-atomic switch may start in the new domain directly; a
software switch ends one epoch and begins another. A direct generated entry
with no adapter may have only its body epoch.

For each domain, sum every admissible context/epoch's live occupancy, add body
WCSU at `Body` on its execution domain only, and add permitted nested demand.
Simultaneously live storage adds with alignment; sequential epochs and
alternative contexts combine by maximum, not sum. A nested root's relative
`Interrupted` domain resolves to the parent epoch's active domain, never a
global stack ID.

`Nestable(maximum_depth)` bounds simultaneously live occurrences on one root
lineage, including the current one; zero rejects. `Masked` forbids covered
nested occurrences. `ProviderDefined` must close to equivalent finite evidence.
Without a proven phase-specific restriction, apply the declared nesting
allowance conservatively to every epoch. Unresolved domains, unknown contexts,
missing endpoints, arithmetic overflow, and unbounded nesting all block a
bounded composition.

## Arrival evidence

Validated installation facts derive the complete context set. Sealed target
rules derive architectural arrival, and emitted stub instructions derive
generated adapter epochs. Direct generated entries rejoin their installed
Terminal stack closure without an opaque-provider receipt.

An opaque adapter supplies an admitted complete context set bound to target,
installed entry, boundary plan, root, provider, and receipt. Its roster must
equal the realization's roster: a valid subset or bare receipt never proves
completeness. Generated, architectural, and opaque origins keep separate
provenance even inside shared epochs.

Target installation derives hardware stack choice from validated hardware
configuration and the complete context set; callers cannot substitute a claimed
frame size or pick a stack independently. A fixed public disposition must match
across every context. `ProviderSelected` must resolve per context to either the
interrupted domain or one exact provisioned domain. Conditional switching may
select different domains only when the target's arrival rule establishes it.

The realization binds the boundary plan's strong commitment, exact installed
code, context-to-body-domain closure, body demand, preemption ceiling, and
every required provider receipt. Matching byte totals or compact report values
cannot hide changed premises. Publication and installation replay the same
composition.

## Foreign callback entry

A target callback-entry plan may continue on the provider's stack under its
containment contract, preflight it against exact Omega WCSU plus target
entry/unwind margin (returning a protocol-valid unavailable outcome on
failure), or switch to a target-supported owned stack with sufficient
provision. Preflight verifies fit for the predicted Omega segment without
adding a source crash cause. Opaque foreign frames stay on the provider domain;
separated-stack profiles return there before another foreign call.

Backing, containment, and detecting an underestimated bound stay separate from
the source machine's crash contract. A stack realization alone is neither a
provisioned lease nor permission to execute.
