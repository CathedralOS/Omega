# A nested helper writes one input and preserves the other input’s bound

The nested machine `hand` returns whichever mutable reference `choose` selects. Its caller passes that reference to `overwrite`, which stores 9 through it. The subsequent read from a four-element array tests which index bound survives the write. See [nested machines](../../../../wiki/spec/language/machines.md#nested-machines-and-identity) and [mutation and subject identity](../../../../wiki/spec/language/state_contracts.md#mutation-and-subject-identity).

| Program | Choice passed to `relay` | Expected result |
| --- | --- | --- |
| [Root](main.omg) and [local](local/main.omg) | `true` selects `chosen` | `other` stays 1, so `items[other]` returns 7. The program checks the marker and the value written to `chosen`, then exits 0. |
| [Invalid local](invalid_local/main.omg) | `false` selects `other` | Writing 9 to `other` invalidates its earlier bound. The checker must reject `items[other]` in the initialization of `indexed`. |

The local pair differs only in that Boolean argument. The array read precedes the runtime comparisons in both programs. Each Build binds the same program entry for the six hosted targets.

```sh
./target/release/xtask sample-gate --filter samples/spec/language/may_write_named_state
```

## Historical validation

The earlier suite also exercised fields, parameters, call results, match joins, named constants, other machines and a selected implementation. The [archived cases and coverage table](https://github.com/CathedralOS/Omega/tree/26430356ee6d01ff443646e0826904afa1d3162b/samples/cli/facts/core/may_write_named_state) preserve those source placements. The runs below refer to that larger suite.

The unchanged original row was measured at `45a95a51f7e69a9f311a6e0a00415847f8fa8d06`, against published base `75119cb23a6452b1889847b02a79015f2df2d5ea`, in [baseline run 41627538646](https://github.com/CathedralOS/Omega/actions/runs/41627538646). All 18 Source cases passed their oracles: nine checked positives and nine intended rejections. All nine pinned positives and all ten positive public projects, including root, produced native/Terminal exit-zero agreement. All nine invalid public projects rejected as intended. Optimized producer profiles, source hashes and raw observations were audited. The original source was already working; no compiler defect is claimed.

The migrated source `03a8bd68bb45d05f948d8d23bb1a1e172829c38d` passed [run 41629361575](https://github.com/CathedralOS/Omega/actions/runs/41629361575). Fresh measurements again show nine checked positives, nine intended bound rejections, nine pinned native/Terminal exit-zero agreements, ten positive public engine agreements including root, and nine intended public rejections. All nine downloaded file hashes, the exact source tree and both optimized profiles were verified. The 18 Source and nine Linux BOTH rows carry that observed source stamp; unrelated record bytes are preserved.

The [published source archive](https://github.com/CathedralOS/Omega/pull/1669#issuecomment-6602976319) retains the measured commit through squash publication. It is 98,502 bytes with SHA-256 `ee76744e109ecdff001712b516066202812ae4fe4c67c319933fcd66dca76c52`; the decoded live comments were checked against the retained local bundle. This archive preserves source, separately from runtime evidence.

Earlier macOS records at `b9060c9ca30d` and `8128744a9d77` remain historical observations, with their original source stamps.
