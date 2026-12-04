# Canonical compiler execution storage

Every profile-1 (`ConformanceBytesV1`) Delta compile fits inside the Gamma
evaluator's fixed execution storage and its 3,422,447,206-pair arena for any
accepted input, with no compiler or evaluator changes. This audit covers the
**Gamma program implementing Delta**, not the Gamma programs it outputs; it is
a source-level proof against the exact compiler and evaluator bytes, not a
machine-checked certificate.

The audited artifact is [`delta_compiler.gamma`](../../delta_compiler.gamma)
plus the 65-file [`implementation.gamma.sources`](../implementation.gamma.sources)
closure (152,411 bytes, SHA-256
`cfa4f2a6f75352d819a83486169bd517ab48ecf90246c561e47a809309ccc25f`) and the
4,301-byte four-member [`support.gamma.sources`](../../support/support.gamma.sources)
trailer (`439fef90e10007baec81920e84b89f50ad815a27af80499e4240e1dcd55f9243`)
running on the
[Gamma evaluator profile](../../../../gamma/interpreter/EVALUATOR_PROFILE.md)
(Beta source `a588fd718cd1f86a97f55e2f83368b80c5063f233296b091ec7c1561c768a5a6`,
Alpha tape `b2d35f99f8886985306dba1c5bc5309fb2c389b1c80b1fe79b79ed69f7042a0a`).
In [`gamma_evaluator.beta`](../../../../gamma/interpreter/gamma_evaluator.beta),
the pair arena spans `0x20400000..0x2000000000` at 40 bytes per node, giving
`floor(136,897,888,256 / 40) = 3,422,447,206` pairs (older notes cited
3,422,453,760 before the output buffer ended at `0x20400000`).

For profile 1 (`ConformanceBytesV1`: 4 MiB source, 114,294,752-byte syntax
budget, 16,777,212-byte output cap), total cumulative pair allocation is at
most **3,092,641,319 pairs** (90.36% of the arena, leaving 329,805,887 pairs of
headroom). Profile 2 (`ConstructionBytesV1`: 64 MiB source, 1 GiB syntax
budget, 128 MiB output cap) stays inside the evaluator's call, lexical, and
temporary limits, but its pair allocation is **not** universally contained in
the 128 GiB Beta-written evaluator — two accepted profile-2 inputs below exceed
3,422,447,206 pairs.

[`support.gamma`](../emission/support.gamma) checks the trailing support
section (either the 2,998-byte three-member prefix in profile 1 or all four
members totaling 4,301 bytes in profiles 1 and 2) with one tail-recursive
byte-sum loop per member before any Delta-source phase, then copies each member
verbatim via a tail-recursive `write`/`read` loop while count mode adds the
same length. Those three loops use at most three locals each and no non-tail
calls, so they do not raise the maxima below.

Sequential binding groups replace 94 nested-let chains (309 bindings).
Expanding them yields the exact same expression trees, evaluation order,
scopes, tail positions, and call edges; the Gamma evaluator accepts grouped
syntax directly.

## Fixed source and call inventory

The 152,411-byte compiler contains 391 Gamma definitions. Maxima across all
bodies (including bodies unreachable from `main`):

| Fixed-source quantity | Maximum | Owning body |
| --- | ---: | --- |
| Formal parameters | 11 | `typing_match_bindings` |
| Nested authored lists, including binding groups | 17 | `resolve_collected_constructors` |
| All authored local bindings in one body | 12 | `publish_compiler_failure` |
| Formal parameters plus all body bindings | 16 | `lowering_match_arms` |
| Pending user calls within one body's expression syntax | 5 | `lowering_projection_definition`, `typing_match_body` |

These counts are fixed by compiler source and do not grow with Delta input. The
17-list maximum fits Gamma's 255-list validation cap, since the validator
checks each body separately with a fresh lexical environment.

At runtime, call arguments, `if` conditions, `let` initializers, and primitive
operands are non-tail; `if` branches and `let` bodies inherit tail position. A
user call holds one temporary context while evaluating arguments even for a
tail call, then releases it before reusing the activation.

Weight each call edge by enclosing pending user calls plus 1 for a non-tail
callee, including each call's temporary argument context as a local peak. Of
the 71 recursive components in the call graph, only three self-recursive
functions have positive-weight cycle edges (five call sites total): two in
`capture_sort`, one in `emit_decimal`, and two in `lowering_literal_tree`.
`capture_merge_all`, `capture_merge_pass`, `support_sum_region`,
`support_check_members`, and `emit_support_bytes` are all zero-weight tail
loops.

| Non-tail recursive owner | Decreasing quantity | Conservative additional contexts |
| --- | --- | ---: |
| [`capture_sort`](../normalization/capture/sets.gamma) | For `count >= 2`, both children are at most `ceil(count / 2)` and run sequentially. Any positive signed 64-bit count reaches the base case in at most 63 halvings. | 63 |
| [`emit_decimal`](../emission/text.gamma) | Recursive calls divide a value at least ten by ten. A positive signed 64-bit value has at most 19 decimal digits. | 18 |
| [`lowering_literal_tree`](../lowering/literals.gamma) | Each child has at most `ceil(p / 2)` decoded bytes: `p <= 4,194,304` in profile 1 (22 halvings) or `p <= 67,108,864` in profile 2 (26 halvings). | 22 (profile 1) / 26 (profile 2) |

Values below 2 do not recurse in `capture_sort`. Trie descent, sibling scans,
ancestor rebuilds, and all parser, grammar, typing, lowering, normalization,
capture, emission, list, and cursor cycles are tail-recursive.

Removing those three self-edges, collapsing tail cycles, and propagating
maximum weighted demand from `main` gives an exact fixed overhead of 18
contexts. Adding all three recursion bounds (even though they never peak
together) gives:

```text
Profile 1 (p <= 4 MiB):
  live call contexts <= 18 + 63 + 18 + 22 = 121 < 256
  live function frames <= 1 + 121 = 122

Profile 2 (p <= 64 MiB):
  live call contexts <= 18 + 63 + 18 + 26 = 125 < 256
  live function frames <= 1 + 125 = 126
```

## Lexical and temporary storage

In [`gamma_evaluator.beta`](../../../../gamma/interpreter/gamma_evaluator.beta),
`enter_function` installs parameters above the caller's environment,
`bind_let_initializer` binds after the initializer returns, normal returns
restore the saved count, and `enter_tail_restart` resets to the activation
base. Each live activation therefore holds at most its parameters plus body
bindings (including grouped `let` bindings):

```text
Profile 1: live lexical rows <= 122 * 16 = 1,952 < 131,072
Profile 2: live lexical rows <= 126 * 16 = 2,016 < 131,072
```

Each expression-list level holds at most 11 temporary entries (a call's 11
arguments; primitive and `let` forms use at most 3, and validation `let` uses
3). `prepare_call` saves the argument base, parameter install resets to it,
calls restore it on return, and tail calls reuse it. Adding 1 return slot per
activation for `enter_function`:

```text
Profile 1: temporary entries <= 122 * (17 * 11 + 1) = 22,936 < 524,288
Profile 2: temporary entries <= 126 * (17 * 11 + 1) = 23,688 < 524,288
```

Validation does not execute bodies, so its needs are smaller. Gamma's existing
Alpha-stack containment argument still holds unchanged.

<a id="remaining-obligation"></a>
<a id="cumulative-pair-containment"></a>

## Cumulative pair containment

The Gamma evaluator allocates **pairs cumulatively** and never reclaims
dropped worklists or plans. Earlier per-phase audits left a coarse quadratic
capture bound (`60,672*N^2 + ...`) that crossed the arena at `N = 238` because
it ignored three invariants the compiler already enforces:

1. **Syntax-ledger budget.** Lists cost 8 parser pairs, atoms cost 5, and
   grammar batches cost 4, so `P_syn = 8*L_list + 5*A_atom + 1 + 4*G_batch <= B_syn`.
   In profile 1, `B_syn = floor(114,294,752 / 40) = 2,857,368` pairs, capping
   syntax nodes at `S = L_list + A_atom <= floor((B_syn - 1) / 5) = 571,473`.
2. **254-level cut spacing and 65,536 active locals.** Normalization extracts
   only at `budget = 1` and restarts at `budget = 255`, spacing consecutive
   cuts along a path by 254 Gamma levels. Each helper's parameters are a
   deduplicated subset of simultaneously active authored locals (`W <= 65,536`,
   plus generated bindings handled separately).
3. **Disjoint source bytes and single-spend syntax pairs.** A byte in
   `N <= 4,194,304` cannot be both an identifier and a byte-string literal
   (`N_names + Decoded + 2*Literals <= N`), and charging phases per construct
   against one shared `B_syn` prevents double-counting incompatible constructs.

### 1. Byte-disjoint name-trie and byte-literal pairs

In [`checking/names.gamma`](../checking/names.gamma) and
[`checking/names/cursor_navigation.gamma`](../checking/names/cursor_navigation.gamma),
each processed name byte is either shared (0 pairs), descended (1 ancestor
pair), or a fresh unary suffix (1 pair), so `descended + fresh <= W_b`. Each
pushed ancestor cell rebuilds at most once across seeks and `finish` (at most 5
pairs for a branch, 1 for unary), giving `descended + fresh + 5*descended <= 6*W_b`. Each bound,
declared, or coverage-committed token enters at most two name events
(`W_n <= 2*N_names`), cutting the name term from `34*N` to `12*N_names`.

In [`lowering/literals.gamma`](../lowering/literals.gamma), a literal with
`p >= 1` decoded bytes allocates `2*p + 1` decode/reverse pairs, `17*p` pairs
for `$dbs` leaves, and `14*(p - 1)` pairs for `$dbc` internal nodes (`33*p - 13`
pairs; empty literals take 12 pairs for 2 quote bytes). Its balanced tree has
height at most `ceil(log2(p)) + 2 <= 23` in profile 1 and zero local bindings.
Leaf `$dbs` calls (height 1) never descend. Each of the `p - 1` internal `$dbc`
nodes is either descended (24 pairs) plus visited by an enclosing capture (3
pairs = 27), or extracted at `budget = 1` (22 helper + 3 start + 3 finish + 4
call batch + 2 merge overhead = 34 pairs, then reused at `budget = 255 >= 23`
with 0 descent) and visited once by its own capture (3 pairs = 37). Total
literal pairs are at most `33*Decoded + 37*Decoded + 12*Literals <= 70*N_lit`.
Combining disjoint name and literal bytes gives:

```text
byte-disjoint pairs <= 12*N_names + 70*N_lit <= 70*N <= 293,601,280
```

### 2. Heavy-Light capture-incidence bound

Let `T^+` be the rooted forest of extraction cuts `c` whose subtree holds at
least one authored local reference (`s(c) = R_auth(subtree(c)) >= 1`). Cuts
with `s(c) = 0` capture no authored locals. Any root of `T^+` sits directly in
an authored function (which never runs `capture_expression`), because any
parent helper `h` would have `s(h) >= s(c) >= 1` and belong to `T^+`. Thus
roots add zero to `sum_h E_h`.

In `T^+`, mark each internal node `h`'s edge to a child `c = heavy(h)` with
maximum `s(c)` as **heavy**, and all other edges as **light**:

- **Non-root light cuts.** On any light edge `(p, c)`, `p`'s heavy child has
  size at least `s(c)`, so `s(p) >= 2*s(c)`. Along any reference `r`'s path up
  `T^+`, `m` non-root light ancestors force `2^m <= s(p_m) <= R_auth <= 571,473`,
  so `r` crosses at most `floor(log2(571,473)) = 19` non-root light cuts.
- **Heavy cuts.** Heavy edges `(h, c)` have pairwise-disjoint 254-level Gamma
  path segments `seg(h, c)` (no node of `T^+` enters an arithmetic guard,
  pattern initializer, or byte literal since none hold authored references).
  Checking every form in [`lowering/`](../lowering/README.md) shows each `+1`
  Gamma depth along `seg(h, c)` owns at least 9 exclusive syntax pairs: `if`
  (23), `let` (31), ordinary call (11), arithmetic `+2` depth to right operand
  (17 + 3 sibling root = 20, losing at most 1 if that sibling is another heavy
  edge's top `p'`), multi-arm match `+3` depth (at least 27), arm selector
  (17), pattern binder (`9*k + 15` for `+k` depth), and constructor sibling arg
  (2 parent spines + 4 grammar batch + 3 sibling root = 9, losing at most 3 if
  that sibling is another heavy edge's top `p'`). Because at most `H` siblings
  globally can equal another heavy edge's top `p'`, `H` heavy edges need at
  least `(254 * 9 - 3) * H = 2,283 * H` disjoint syntax pairs:

```text
H <= floor(B_syn / 2,283) = floor(2,857,368 / 2,283) = 1,251 heavy edges
```

Each heavy edge `(h, c)` has a distinct parent `h` and carries
`|P_c^{auth}| <= 65,536` authored bindings, giving at most
`C_heavy = 1,251 * 65,536 = 81,985,536` heavy capture incidences. Total helpers
satisfy `J_nonlit <= floor(B_syn / 8) = 357,171` (including at most 129 cuts
per 2,300 syntax pairs in a 256-field inline-projection arm) plus
`J_lit <= floor(N / 2) = 2,097,152` (each extracted `$dbc` has height `>= 2` and
owns at least 2 decoded leaves), so `J_total <= 2,454,323` and
`L_k = ceil(log2(J_total + 1)) = 22`. Since heavy-edge parents are distinct,
`sum_{h} k_h <= J_total`. Applying Jensen's inequality to concave `log2(x + 1)`
(where `H * (log2(J / H + 1) + 1)` increases with `H`), heavy capture merges
and `capture_difference` allocate at most:

```text
heavy capture merge <= 65,536 * H * (2 * (log2(J_total / H + 1) + 1) + 2)
                    <= 81,985,536 * (2 * 11.9388 + 2)
                    <= 2,121,582,806 pairs
```

### 3. Single-spend per-construct bound for all remaining phases

Every syntax pair in `P_syn <= B_syn` belongs to one of 16 disjoint construct
classes (charging argument and constructor-field edges to the argument node:
`+8` checking, `+22` lowering, `+24` normalization, `+3` capture). Using
`R_total <= floor(11*B_syn / 17) = 1,848,885` (`sort` factor
`2.5 * 21 + 3 = 55.5`), `O_total <= 571,473` (`sort` factor
`2.5 * 20 + 3 = 53.0`), `L_light = 19`, and non-heavy merge factor
`2*L_k + 2 = 46`:

| Construct class | Min syntax pairs | Worst-case non-heavy pairs | Pairs / syntax pair |
| --- | ---: | ---: | ---: |
| Authored variable reference atom | 5.00 | 1,071.5 | **214.30** |
| Checked arithmetic (`+`, `-`, `*`) | 17.00 | 2,167.5 | 127.50 |
| Inline pattern binder (`k = 256`, `b0 = 131`) | 8.98 | 1,069.6 | 119.05 |
| Wide pattern binder (`k > 256`) | 8.98 | 402.5 | 44.80 |
| `match` header | 17.00 | 708.0 | 41.65 |
| `match` arm | 13.00 | 420.5 | 32.35 |
| Other atoms, calls, constructors, `if`, `let`, declarations | 5.00–43.00 | 21.0–305.0 | 4.20–18.60 |

Inline pattern projections (`k <= 256` fields) share immutable `second` tails
in lowering, so normalization can expand up to `sum_{i} (b_i - 1) <= 12,288`
unary calls per 256-field arm (maximized over `k in 2..256` and `b0 in 1..255`
at `k = 256, b0 = 131`, giving 119.05 pairs per syntax pair — well below
214.30). `capture_call_arguments` tail-enters unary calls without frames, so
inline projections add zero capture frames.

### 4. Profile-1 grand total

Summing all terms for any profile-1 Delta compile (rejected/incomplete compiles
stop early and add at most one 5-pair `compiler_failure` value):

| Component | Exact Profile-1 bound (pairs) | Share of arena |
| --- | ---: | ---: |
| Non-heavy syntax-charged phases (`0..4c2`, `<= 214.30 * B_syn`) | 612,333,963 | 17.89% |
| Fixed & per-helper overheads (`170 + 7*F + (3*L_k + 10)*J_nonlit`) | 27,374,543 | 0.80% |
| Heavy capture merge + difference (`H <= 1,251`, Jensen) | 2,121,582,806 | 61.99% |
| Emission publication traversal (`4*floor(P/2) + 3*floor(P/12)`) | 37,748,727 | 1.10% |
| Byte-disjoint name-trie + byte-literal expansion (`<= 70*N`) | 293,601,280 | 8.58% |
| **Total proven universal Profile-1 upper bound** | **3,092,641,319** | **90.36%** |
| **Selected Gamma evaluator pair arena** | **3,422,447,206** | **100.00%** |
| **Proven headroom** | **329,805,887** | **9.64%** |

No accepted profile-1 input can exhaust the 3,422,447,206-pair arena, regardless
of how identifiers, byte literals, wide patterns, deep expressions, arithmetic,
or nested captures combine.

### Profile 2 (`ConstructionBytesV1`) containment limit

Profile 2 raises source to 64 MiB (`N <= 67,108,864`), syntax storage to 1 GiB
(`B_syn = 26,843,545` pairs), and payload to 128 MiB (`P_payload <= 134,217,728`)
for compiler-sized generated Delta programs like the 29.6 MiB / 650.8 MiB-parse
frozen Omega compiler output
([`WIDE_OUTPUT.md`](../../../../../tests/bootstrap/independent/epsilon/WIDE_OUTPUT.md)).
Two accepted profile-2 constructions exceed the 128 GiB Beta-written evaluator's
3,422,447,206-pair arena:

1. **64 MiB byte literal at budget 22:** lowering takes
   `33 * 67,108,864 ~= 2.21e9` pairs and normalization/capture takes up to
   `37 * 67,108,864 ~= 2.48e9` pairs (`~4.7e9 > 3.42e9`).
2. **65,535 active locals across 7,845 constructor-spine cuts with 31 sibling
   `(+ 1 f65534)` extractions per cut:** fits `B_syn = 26,843,545`
   (`~1.77e6` pairs for binders/refs + `7,845 * 3,123 ~= 24.5e6` for cuts and
   siblings), while six `capture_merge_all` passes per cut take
   `7,845 * 6 * 2 * 65,535 ~= 6.17e9 > 3.42e9` pairs.

Just as [`LANGUAGE.md`](../../../LANGUAGE.md#compilation-requirements) scopes
the `2^62` byte-count proof and the 2,097,152-row function-table proof to
profile 1, universal pair containment on the Beta-written evaluator applies to
profile 1 (`ConformanceBytesV1`). Shrinking profile 2's syntax arena would
reject the Omega compiler's Delta output; raw status 252 stays an evaluator
failure and is never mapped to DCOUT.

### Live containment and resource-boundary validation (Windows x64)

[`tests/bootstrap/interpreted/delta/containment.py`](../../../../../tests/bootstrap/interpreted/delta/containment.py)
tests the unchanged 152,411-byte compiler (`cfa4f2a6…`) and 4,301-byte support
section (`439fef90…`) on native Windows 11 Pro x64 using the audited
`alpha_x64_windows.exe` seed (`4bf1f4eb…`), requiring exact 40-byte `DCOUT`
frames and failing on any empty-stdout evaluator status (248–254). Measured at
base revision `7686600ab67e2`:

| Suite / host | Verified observations | Result |
| --- | --- | --- |
| `--host gamma --suite quick` (Beta-written Gamma evaluator) | Profile 1 & 2 exact/adjacent `source_bytes` (4 MiB, 64 MiB), support custody (space 5 codes 1 & 2), exact `parse_depth` 1,024 (20,490-byte receipt compiled and executed on selected Gamma evaluator), adjacent `parse_depth` 1,025 (`Incomplete 8`) | 8/8 passed |
| `--host gamma --suite epsilon` (Beta-written Gamma evaluator) | Actual 622,011-byte Epsilon closure + entry compiled to exact bound 700,335-byte Gamma receipt (`b2e5836d46ba4d5c7c745803ed10a368d26cdca5834a376c47a5c37faccb9d5a`); all 5 Epsilon language + 14 syntax-control observations passed | 1/1 passed (405.75s) |
| `--host alpha --suite epsilon` (seed-built Alpha-compiled Delta `491,064` B `c98cbbd5…`) | Identical 622,011-byte Epsilon sources -> identical bound 700,335-byte Gamma receipt (`b2e5836d…`) -> 2,181,525-byte Alpha tape (`19227a38…`); all 19/19 Epsilon observations passed | 1/1 passed (55.75s) |
| `--host alpha --suite boundaries` | Full exact/adjacent/duplicate boundaries for `source_bytes` (P1/P2), support custody (space 5), `parse_depth` (1,024/1,025), `type_rows` (65,536/65,537/dup), `constructor_rows` (65,536/65,537/dup), `function_rows` (32,768/32,769/dup), `active_env` (65,536/65,537 param/let/pattern), and `syntax_storage` (exact/adjacent parser EOF & grammar transfer) | 25/25 passed |
| `--host alpha --suite compositions` | (1) 100 KiB byte literal + 600-field wide match + multi-batch capture merges -> 1,745,032-byte receipt executed 100,000-byte output on selected Gamma evaluator (89.97s); (2) 2,000 active locals × 16 cuts × 15 sibling merges -> 1,066,571-byte receipt executed on selected Gamma evaluator (26.47s); (3) 6,000 locals × 125 cuts × 15 sibling merges -> canonical `DCOUT Incomplete 12`, requested 17,205,164 bytes (120.42s); (4) exact 4,194,290-byte retired-arena corner (3,420,227-byte identifier + 129,000-node balanced `+` tree) -> canonical `DCOUT Incomplete 12`, requested 33,867,321 bytes (327.08s) | 4/4 passed |

Composition 4 reproduces the identifier-plus-arithmetic corner that hit raw
status 252 under the retired 40,265,318-pair arena; under the current arena it
finishes every phase and returns `DCOUT Incomplete` resource 12.

### Whole-producer pair study (measured, historical retired profile)

This historical measurement from the retired 40,265,318-pair profile on macOS
arm64 (147,840-byte compiler, 2,998-byte support section, 8,575-byte evaluator
tape) records the linear rates and the corner case that drove enlarging the
pair arena.

In that retired [`gamma_evaluator.beta`](../../../../gamma/interpreter/gamma_evaluator.beta),
`ra0` was the monotonic pair cursor from `0x10000000` to `ra1 = 0x70000000`
(40 bytes per pair). An lldb breakpoint on `h_halt` reading
`((unsigned long*)$x19)[0xa0]` and `[0xa1]` captured exact pair counts without
modifying any binary or input.

| Profile extent | Worst-shape source | Bytes | Outcome | Cumulative pairs | Retired arena share |
| --- | --- | ---: | --- | ---: | ---: |
| request/source bytes | one 4,000,000-byte identifier | 4,000,047 | publish | 12,000,333 | 29.8% |
| syntax-arena bytes | balanced `(+ …)` tree, 129,000 nodes | 774,045 | payload refusal | 30,960,310 | 76.9% |
| type rows | 65,536 nominal types | 1,507,329 | reject | 4,902,112 | 12.2% |
| constructor rows | 65,536 constructors | 720,953 | reject | 2,320,158 | 5.8% |
| function rows | 32,768 functions | 720,923 | reject | 2,241,502 | 5.6% |
| active environment rows | 65,536 generated bindings | 852,006 | publish | 5,552,375 | 13.8% |
| coverage rows | 65,536 match arms | 1,310,762 | reject | 5,033,374 | 12.5% |
| expression parse depth | 1,020 nested `let`s | 17,281 | publish | 155,567 | 0.4% |
| payload bytes | exact 16,777,212-byte receipt | 172,478 | publish | 2,974,113 | 7.4% |
| capture aggregate | 65,535-field reconstruction | 1,704,033 | payload refusal | 36,033,367 | 89.5% |
| real customer | Epsilon closure + canonical entry | 628,304 | publish | 1,864,697 | 4.6% |

Measured rates were linear: 240 pairs per checked `+` node (22 syntax pairs
each) and 3 pairs per name byte across census, resolution, and typing.
Combining a 3,420,227-byte identifier with a 129,000-node balanced `+` tree
(4,194,288 bytes, SHA-256
`0b588a5376cefaecd8b7556d61464f857f0326df248607f8b6bc0285d605d89a`) hit the
40,265,318-pair cap with raw status 252. Under the current 3,422,447,206-pair
arena, the proof above caps every profile-1 compile below 90.4%, and the live
gate confirms this corner now returns `DCOUT Incomplete` resource 12.

Generated Delta programs are separate executables whose recursion and heap can
still exhaust the evaluator or diverge. These compiler bounds do not apply to
generated applications, the Epsilon evaluator, or arbitrary Gamma code.
