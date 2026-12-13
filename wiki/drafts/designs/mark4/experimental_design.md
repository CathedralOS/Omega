# Experimental design

## Experiment boundary

A, B and C below are variants of the Omega-written compiler. Use the same Rust binary to build each variant and record the resulting hosted binary hashes. Run the unchanged Rust compiler on the fixtures as a separate control. Compare existing observable outputs where internal traces differ. Record an unavailable observation as unknown.

## First decision

Can a local change to the loader preserve the imported function contract at lower cost than a shared mechanism? Start with the [four caller outcomes](facts_and_obligations.md) and the historical leads [#15237](https://github.com/CathedralOS/Omega/pull/15237) and [#15224](https://github.com/CathedralOS/Omega/pull/15224). Check the current behavior before building any prototype.

1. Pin the source revision, compiler binaries, library, target, Build selection and host. Record the actual phase path. Have a second author derive expected results and refusal obligations independently.
2. Run direct and imported variants. Insert 0, 18 and enough unrelated declarations to observe eviction. Trace the eviction itself. Count an unexercised path as missing coverage. Permute imports and put the same local name in two packages.
3. Compare resident and evicted runs at resolution, instantiation, lowering, checking and publication. Locate the first divergent semantic observation. A changed source offset alone is expected.
4. Compare A (unchanged), B (smallest owner-local repair) and C (typed correspondence plus explicit invalidation). Hold the fixtures fixed. If A already passes, use a deliberate isolated mutation to assess detection and record the original defect as unreproduced.
5. For accepted cases, compare Psi and native execution separately to expected outputs. For refused cases require the intended obligation and source subject. A timeout, unsupported route or crash is inconclusive.

## Extend only after that decision

Add a generic dispatch row, a join with one changed storage version and the [merge and motion cases](transformation_semantics.md) separately. Then combine them. Check Rust and hosted producers against both receivers, recording all four cells. Corrupt a reference while preserving byte count. Include valid and unauthorized inputs. Capture the actual selected native pass and independently decode the original operand and result.

Start with small fixtures. Expand to floor, generics_heavy, the Omega compiler, Squalr, Prism and a math kernel as available. Record each unsupported workload and denominator. Run heavy checks on the LAN VMs under the repository's normal resource limits. Stop on runaway growth.

## Reproduction record

Publish exact invocations and input hashes with each result. This proposed study ships no new CLI flags. Use the repository's [testing guide](../../../development/testing.md) and verify command availability on the pinned revision.

```text
case | revision | compiler hash | host | target | policy | variant
expected subject and outcome | observed result | first divergence
path exercised | evidence | exit status | wall time | peak RSS
```

Randomize paired runs on the same host. Separate cold and warm starts. Predeclare repetitions, timeout, memory ceiling and meaningful effect size before collecting samples. Report paired changes and 95% intervals per workload, plus raw observations. Never mix diagnostic time into ordinary compilation measurements.
