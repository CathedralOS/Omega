# Independent review brief

**Do not merge this draft or delete its head branch.** You may redesign the Omega-written compiler freely for this experiment, including replacing the RFC's proposed mechanisms. Keep Rust fixed as the reference. Report negative results as well as wins.

Commit and push each checkpoint. A local worktree and a PR comment are insufficient to preserve code. For parallel variants push separate named branches and record their remote refs and commit hashes in the review. Only commits pushed or explicitly integrated into `work/docs-mark4-rfc` are part of that shared branch. Coordinate shared updates, fast-forward only, and verify the remote head after pushing. Preserve the original comparison commits. Closing the PR and deleting a branch are separate operations.

Start from the draft PR head on `work/docs-mark4-rfc`. Record the exact commit you read. Use a separate worker and branch for proposed changes so reviewers can compare the same starting point. Read [the decision request](README.md) and the [experiment](experimental_design.md) first.

## Questions for separate reviews

| Area | Try to disprove |
| --- | --- |
| IV-A · Identity | An owner and a local index suffice. Find a counterexample involving reuse, shadowing or specialization. |
| IV-B · Obligations | A complete summary suffices. Write a negative caller independently and challenge the obligation set. |
| IV-C · Edits | A shared edit protocol is cheaper to maintain. Show a local repair or a rewrite it cannot express safely. |
| IV-D · Lifetimes | The proposed metadata remains bounded. Find the smallest input that pins an evicted window or expands dependency storage. |
| IV-E · Independent validation | The test detects wrong behavior. Make both implementations agree on a wrong result, or make a forbidden pass appear to run. |

Keep the independent expectation separate from the implementation being judged. For example, the receiver reviewer corrupts producer bytes, and the transformation reviewer derives affected operands without invoking the optimizer. Report what is already enforced and whether the proposal duplicates it.

## Historical concerns and proposed checks

The codes below preserve the order of the 18 concerns from the historical five-reviewer audit summarized in the [overview](README.md). They are leads to reproduce. No private audit files are needed to understand the questions. Inspect the [Rust compiler](../../../../source-rust/subsystems/compiler/), [Omega compiler](../../../../source/subsystems/compiler/) and [governing specification](../../../spec/) at your pinned revision.

| Code | Concern | First discriminator | Scope |
| --- | --- | --- | --- |
| S | Streamed contracts | Resident and evicted callers agree on the independently expected precondition and guarantee | First slice |
| X | Proof coverage | Put a false clause on an uncalled admitted generic row, then remove a quotient independence proof | Independent obligations |
| D | Exact identity | Collide two scoped keys and exhaust a table separately | First slice |
| B | Build selection and receipt | Trace empty selection and one rollback through suppliers to actual stage inputs | Integration |
| T | Psi edits | Relocate all operand roles and parallel borrow evidence together | Edit study |
| G | Progress closure | Compare incremental progress checks with full replay after changing a loop edge | Edit study |
| R | Saved Psi receiver | Reject a dangling cross-reference in an otherwise decodable module | Integration |
| N | Native phase execution | Trace the selected result into allocation even if image bytes match | Integration |
| W | Canonical output | Cross-read both producers' artifacts including owners and actual selections | Integration |
| I | Effects and launch | Withhold a required provider and separately perturb frame layout | Release check |
| J | Fact flow | Join divergent field versions and distinguish an exhausted search from a proved bound | Edit study |
| M | Typed lowering | Vary only projection, lifetime or extent and compare exact lowered subjects | First slice extension |
| V | Native proof accounting | Swap a same-cost literal and independently reconstruct each required premise | Integration |
| K | Capacity | Exhaust an insertion halfway and inspect every parallel table | First slice |
| H | Qualification | Pin one Linux candidate and record the first failure for product-only and full builds separately | Release check |
| P | Cold publication | Attribute exclusive costs and compare judgment-local reuse against replay | Measurement |
| A | Alternative retention | Compare extracted and placed costs while preserving a feasible original choice | Separate optimization study |
| U | Construction | Bind the exact successor input and independently replay construction | Separate bootstrap study |

For historical context see the [hosted sample work](https://github.com/CathedralOS/Omega/pull/14619), [saved Psi gate](https://github.com/CathedralOS/Omega/pull/15195) and [placement experiments](https://github.com/CathedralOS/Omega/pull/14837). Do not add counts from overlapping revisions. Qualification, bootstrap and optimization have distinct exit criteria.

## Response template

* **Decision** — keep the local fix, extend one mechanism, or reject it.
* **Evidence** — revision, paths, exact commands, observed and expected outcomes. Label source inspection and unexecuted hypotheses.
* **Strongest counterexample** — smallest program or edit, first broken boundary, and a positive control.
* **Simpler alternative** — existing owner or API, implementation cost, expected memory and trust impact.
* **What would change your mind?** Give one falsifiable test and identify remaining uncertainty.
