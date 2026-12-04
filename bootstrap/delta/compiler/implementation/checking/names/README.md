# Exact-name construction cursors

[`../names.gamma`](../names.gamma) implements ordinary exact-name lookup and
insertion. The helpers in this directory share that sparse-trie layout while
keeping a focus cursor across consecutive names for four builders:

- [`../collection.gamma`](../collection.gamma) collects global declarations in
  authored order and checks row limits. It keeps separate type, constructor, and
  function cursors, then finishes them into the ordinary global catalog.
- [`../declarations/functions.gamma`](../declarations/functions.gamma) catalogs
  function parameters left to right. It updates a local-name cursor while
  resolving parameter annotations and checking active-row limits, then finishes
  the trie for body checking.
- [`../declarations.gamma`](../declarations.gamma) starts from the completed
  census tries. It keeps complete nullary constructor rows, replaces payload
  constructor and function rows once their types resolve, then finishes both
  typed catalogs. The original census roots stay available for cross-checks
  throughout the pass.
- [`../types/matches.gamma`](../types/matches.gamma) keeps a private cursor for
  each match's seen constructors. It commits only after binder checks, and
  nested matches keep independent immutable state. Exhaustiveness checks the
  distinct count; no later phase reads this trie.

Downstream phases receive ordinary tries, not cursors.

[`cursor.gamma`](cursor.gamma) defines the cursor record, endpoint helpers, and
finish logic. [`cursor_navigation.gamma`](cursor_navigation.gamma) moves to an
exact source name by keeping its shared prefix, climbing departed parents, and
descending existing byte edges. [`cursor_commit.gamma`](cursor_commit.gamma)
inserts a missing terminal or child once the caller accepts the row, or replaces
an existing terminal after resolution without altering child edges.

A cursor holds its focus depth, a source offset naming that prefix, the sparse
trie at the focus, and a counted immutable ancestor spine. Ancestors store
complete tagged tries, including terminal options and all live or superseded
sibling rows. Seeking rebuilds only departed prefixes; committing defers shared
ancestors. Earlier cursors and finished roots remain immutable and usable.

Seeking never inserts rows. Callers keep their own check order: global
duplicates precede row-limit checks, type limits precede constructor collection,
and parameter conflicts precede annotations and row limits. No later declaration
or parameter runs after an error. Callers keep control of counters, per-type
tags, and metadata payloads. Names compare byte for byte, including prefix
endpoints; pair addresses never act as booleans or IDs. Navigation and long
fresh suffixes use tail loops, so call depth does not grow with identifier
length.

This cursor is shared working state, not a new trie representation or a sorting
pass. General lookup and insertion in `../names.gamma` stay unchanged. It cuts
rebuilding when consecutive names share prefixes, while arbitrary name order
keeps identical behavior without promising the same savings. It does not raise
any Gamma limit or turn evaluator resource failures into compiler diagnostics.

The [customer cost investigation](../../../../../../wiki/drafts/reference/bootstrap_cost_review.md#delta-simplification)
compares prefix reuse with root rebuilding on the Epsilon source. It supports
keeping this implementation as-is, without claiming the customer needs it to fit
or that boundary compliance is complete.

Trie tag `0` means empty. Tag `1` holds a terminal option and sparse child rows.
A nonterminal with one child instead uses `(pair (byte + 2) child)`: one pair
per byte, with no empty terminal or singleton child list. Source identifier
bytes cannot collide with tag `0` or `1`. Lookup and ancestor rebuilds read this
form directly. Adding a prefix terminal or sibling expands only that node into
tag `1`, keeping its existing edge. Terminal nodes keep tag `1` even with no
children. No deletion or recompression pass is needed.

For a fresh length-`L` name later visited and rebuilt during declaration
resolution, the unary path, ancestor spine, and rebuilt unary path each cost 1
pair per byte instead of 5, 1, and 5. Branch and terminal costs are separate.
This is a per-path argument, not a bound on the full compiler or all inputs.

## Pair accounting

This section charges every pair allocated by `../names.gamma` and the cursor
helpers, matching the style of the
[normalization audit](../../normalization/README.md#traversal-and-rebuild-pairs).
Parser and grammar pairs are excluded because the
[syntax storage limit](../syntax/README.md#syntax-storage) caps them below
2,857,368 pairs at 40 bytes each.

| Site | Pairs | Charged per |
| --- | ---: | --- |
| `name_trie_find_option` / `name_trie_find_packed_option` | <=2 | lookup (unary miss marker and absent-terminal option) |
| Ancestor spine cell `(pair focus ancestors)` / `(pair trie ancestors)` | 1 | descended existing edge |
| `name_trie_build_path` unary node | 1 | fresh suffix byte |
| `name_trie_new_path` terminal node | 3 | fresh name |
| `name_trie_with_terminal` | <=7 | terminal committed on an existing node |
| `name_trie_with_child` | <=10 | divergent-edge commit point |
| `name_trie_replace_child` on a unary parent | 1 | rebuilt ancestor level |
| `name_trie_replace_child` on a branch parent | <=5 | rebuilt ancestor level |
| `identity_cursor` record | 3 | seek |
| `identity_cursor_commit` wrapper | 1 | commit |
| `identity_cursor_replace` | <=8 | resolved-row replacement |
| `identity_cursor_present` | <=1 | presence check |
| `empty_identity_cursor` | 4 | builder |

The 5-pair limit for rebuilding a tag-1 branch node comes from 2 pairs for its
tag and terminal option plus 3 pairs to prepend one
`(pair stored-byte (pair child rest))` row. Replacement does not copy younger
siblings over the old row: exact-byte lookup stops at the first matching row,
leaving any superseded row unreachable in the new version while keeping older
immutable snapshots intact. Presence checks scan existing rows without
allocating, and missing rows remain errors. Source identifiers have 63 valid
bytes (26 uppercase, 26 lowercase, 10 digits, underscore; see
[`../source.gamma`](../source.gamma)). Retained predecessors can make a child
list longer than 63, but lookup still stops at the newest match, so repeated
replacements pay only for prepends rather than copying siblings at every level.

### Builder aggregates

Call each seek, commit, replace, or plain insert a name event, and let `W_b` be
the total bytes of names a builder processes. A cursor seek leaves
`depth_before - common` levels and descends `depth_after - common` existing
edges, so over a builder's run `departed + final depth = descended` exactly.
Departed rebuilds, descended spine cells, and fresh suffix bytes are each at
most `W_b`. Plain `name_trie_insert` rebuilds exactly its descended levels, so
the same `W_b` bound holds. One finish per builder rebuilds its remaining depth,
at most the last name's length. Each cursor event allocates at most
`19 + descended + fresh + 5*departed` pairs (cursor record, miss marker,
presence check, and commit work), and each plain insert allocates at most
`15 + descended + fresh + 5*rebuilt`.

### Whole-compiler rollup

Across all builders, let `V <= S` be the name-token occurrences that are bound,
declared, or recorded for match coverage (declaration, parameter, `let`, and
pattern binder names, plus match-arm constructors), where `S` is the retained
syntax-node count and `N <= 4,194,304` is the source byte length. Each token
enters at most two events — census commit and resolution seek for declarations,
catalog commit and lowering bind for parameters, checking and lowering binds for
`let` and pattern binders, and one coverage seek/commit for match arms — so
`E_n <= 2*V` events total `W_n <= 2*N` bytes. Resolved-row replacements satisfy
`K_r <= V`, builders total `F + M + 5` for `F` functions and `M` matches, and
lookups total `Q <= 3*S + 1`.

```text
name-trie and cursor pairs
  <= 2*Q + 19*E_n + 8*K_r + 4*(F + M + 5) + 6*W_n
  <= 6*S + 2 + 38*V + 8*V + 4*S + 20 + 12*N
  <= 10*S + 46*V + 12*N + 22
```

Because `descended + fresh <= W_b` (each byte is shared, descended, or a fresh
suffix) and every pushed ancestor cell is rebuilt at most once
(`departed + final depth = descended`), per-byte cost is
`descended + fresh + 5*descended <= 6*W_b <= 12*N`, tightening the earlier
`17*W_n = 34*N` bound. Combined with the syntax-ledger and Heavy-Light capture
bounds in the
[cumulative pair containment proof](../../boundary/execution_storage.md#cumulative-pair-containment),
every accepted profile-1 input fits inside the Gamma evaluator's
3,422,447,206-pair arena.
