# Representation lifetimes

A summary can be complete even after source bytes are released. Keeping an entire syntax tree alive through one borrowed span would defeat the purpose of streaming. Measure the cost of the shortest complete representation.

| Data | Last required use to demonstrate | Candidate release rule |
| --- | --- | --- |
| Source window | Declaration extraction and diagnostic ownership | Evict after every required reference resolves to surviving storage |
| Formal and contract rows | Instantiation and call lowering | Release only after all future callers have a complete route to the clauses |
| Version and control-flow facts | Last dependent proof or edit | Retire on invalidation, or retain a scoped witness if still needed |
| Edit map | Remapping, dependent checks and commit | Drop scratch after all consumers are updated |
| Portable evidence | Receiving boundary | Follow the artifact contract and authorization policy |
| Research trace | Independent comparison | Retain outside ordinary compilation with the pinned experiment |

## Measurement

Record live and peak bytes by table, row counts, capacities, reallocations, copied bytes, source windows pinned and process peak RSS. Keep scratch and retained output separate. Report simultaneous high-water marks because individual table peaks may occur at different times. Record untracked memory explicitly.

Measure three variants with identical inputs and settings. Compare current behavior, a minimal complete summary, and an indexed summary with the proposed correspondence data. Run diagnostics off and on separately. Record the first input size where overhead changes materially.

## Adversarial release test

Force two evictions, reuse the original slot for another package and request the first helper again. Verify both a legal invocation and the source location of a rejected one. Repeat with insufficient capacity. A dangling span, accidental retention of the entire window, partial summary or successful lookup of the replacement package defeats the proposed policy.
