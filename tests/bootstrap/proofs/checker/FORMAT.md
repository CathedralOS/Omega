# Ground equality inner format

[Envelope](REQUEST.md) | [Checker](README.md) | [Full subject](../beta_encoding/ACCEPTANCE.md)

This document defines the binary inner format, not an accepted checker or
certificate. [Layout admission](LAYOUT.md) scans physical fields,
[theory formation](FORMATION.md) checks conservative definitions,
[ground checking](GROUND.md) validates owner and witness term tables and root
sorts, [structural comparison](COMPARISON.md) compares term syntax with
session-scoped memoization, [checked substitution](SUBSTITUTION.md) verifies a
clause body under syntax-derived bindings, and [proof checking](CHECKING.md)
verifies every proof row and the owner root under a combined generic budget. The
full Beta theory, complete Beta certificate, and artifact acceptance remain
separate steps.

## Common physical representation

Each section begins with four literal magic bytes. Every remaining field is a
four-byte little-endian unsigned word with its high bit clear, including tags,
counts, references, and record lengths. The format contains no padding, optional
fields, names, strings, digests, or extensions. These wire words do not add
arithmetic or integer constants to the theory.

`record(fields...)` means a length word giving the number of payload words that
follow, followed by those exact words. Nested records include their own length
word in the enclosing payload count. `table` means a row count followed by that
many records. Fields must consume each record and section completely; unknown
tags, extra fields, partial words, and trailing bytes fail.

All row IDs are implicit one-based positions; zero is never a valid row
reference. Counts and zero-based argument or variable positions may be zero.
Producers cannot assign row IDs, so they cannot alias or redefine rows. Check
every count against remaining bytes before looping or allocating: a record
payload fits only when its word count is at most remaining bytes divided by
four. Advance the cursor only after that subtraction check. Nested records
cannot extend past their enclosing record.

## Theory section: `GTH1`

The section contains, in order:

```text
magic "GTH1"
sort_count
constructor_table
function_table
exact end
```

Sort IDs are `1..sort_count`, with at least one sort required. Constructors and
functions use separate ID spaces distinguished by application tags. Their ID is
their position in this owner-supplied theory, never a textual name or
certificate claim.

A constructor record contains:

```text
result_sort, argument_count, argument_sorts[argument_count]
```

A function record contains:

```text
result_sort, argument_count, argument_sorts[argument_count],
mode, selected_argument, clause_table
```

Mode 0 is a single nonrecursive variable clause: `selected_argument` must be zero
and there must be exactly one clause. Mode 1 is constructor case analysis:
`selected_argument` is a zero-based argument index below the arity, and clauses
appear in increasing constructor ID order covering every constructor that
returns that argument's sort. Empty case splits over uninhabited sorts are
disallowed because formation requires every sort to have a finite inhabitant.
Any other mode fails.

A clause record contains:

```text
constructor, template_table, body
```

In mode 0, `constructor` must be zero. In mode 1, it names the matched
constructor. `body` names a row in this clause's nonempty template table. Every
template row is checked, even if `body` does not reach it.

### Clause-local variables and templates

An arity-`a` mode-0 clause binds variable slots `0..a-1` to the function
arguments with their declared sorts. A mode-1 clause matching argument `s` binds
slots `0..a-1` except `s` to the other arguments; slot `s` is **unbound**. For a
constructor with `k` fields, slots `a..a+k-1` bind its immediate children in
field order with the constructor's argument sorts. No other slot is bound.
Patterns are linear by construction, with no renaming map, nested pattern,
repeated binder, or binding to the matched parent.

Each template row is one of:

```text
record(0, variable_slot)
record(1, constructor, argument_count, children[argument_count])
record(2, function, argument_count, children[argument_count])
```

Template children refer strictly backward within the same clause's table and
cannot reference another clause, an owner term, or a certificate term. Slots
resolve only in this clause's environment. Sorts are inferred from that
environment and theory signatures, never from unchecked annotations.
Applications must match declared arity and argument sorts, and the body must
match the function's result sort.

Calls in function `f` may target any function below `f`. A direct self-call to
`f` is allowed only in mode 1, and its selected argument must be a variable row
naming an immediate constructor-child slot of the selected sort. A smaller
template row number does not prove structural decrease. Calls above `f`, mode-0
self-calls, and computed or reconstructed selected arguments fail. These rules
apply to unused template rows as well. The
[formation argument](FORMATION.md#conservative-definition-soundness) also
requires declared sorts to be finitely inhabited; physical decoding alone does
not validate a theory.

## Proposition section: `GPR1`

```text
magic "GPR1"
owner_ground_term_table
left, right
exact end
```

The table holds only constructor and function application records (tags 1 and 2,
same field order as templates); variables are forbidden. Children refer strictly
backward within this table. Both root fields reference rows in this table with
the same inferred sort. Every row must be a well-sorted ground term, even if the
root never reaches it.

The artifact owner supplies this entire section and the theory section
independently. For the first complete target, they encode
`encode_Beta(S, source_limit, output_limit) = Success(T)`. Source and tape
bytes, words, and limits are ordinary constructor terms in that theory; no byte
literal, host assembler output, or hash becomes a trusted checker operation.
Verifying the source and tape remains the artifact owner's job outside this
generic format.

## Certificate section: `GCE1`

```text
magic "GCE1"
witness_ground_term_table
proof_table
exact end
```

Let `R` be the owner term count. Witness row `i` has global ID `R+i`, which must
fit the administrative word. Its children may reference any owner term or
earlier witness term (`1..R+i-1`). This read-only extension preserves owner term
IDs and stops the owner root from depending on producer rows. Kind, arity, and
sort checks match owner ground terms. Both sharing and duplicate terms are
legal; the format does not enforce a single canonical DAG.

Every proof row starts with `rule, left, right`, where both term IDs name
well-sorted ground terms of the same sort in the combined owner-plus-witness
table. Rule payloads are:

| Rule | Exact record payload | Required relation |
| --- | --- | --- |
| 1 Reflexivity | `1, left, right` | The two terms agree structurally. |
| 2 Symmetry | `2, left, right, premise` | The earlier premise concludes `right = left`. |
| 3 Transitivity | `3, left, right, first, second` | Earlier premises conclude `left = middle` and `middle = right`, with structurally equal middle terms. |
| 4 Congruence | `4, left, right, count, premises[count]` | Same application tag and symbol on both sides; count equals their arity; each ordered earlier premise relates the corresponding arguments. |
| 5 Unfolding | `5, left, right, clause` | Left applies a formed function; its one-based local clause matches syntactically, and its body under the derived binding equals right. |

Premises are proof-row IDs strictly below the current row, never term IDs. Every
proof row is checked, including unused rows. The proof table must be nonempty,
and its **last** row must conclude the owner root in the exact orientation.
Producers cannot pick a conclusion row or leave a premise unchecked. Root
matching is structural, not row-ID equality.

In unfolding, mode 0 binds every argument of the left call. Mode 1 first
requires the selected argument of the left call to be an explicit constructor
application matching the stated clause; its children fill the clause's child
slots. Defined functions are never evaluated silently to choose a clause. The
checker compares the right term against the template under that exact binding
without inventing variables or normalizing either side, deriving the
substitution from checked syntax instead of trusting a supplied map or expanding
an intermediate tree.

## Comparison and finite execution

Structural equality compares application tags, symbol IDs, and ordered children
without evaluating definitions. Identical validated scalar term IDs in the same
request may shortcut directly. Gamma pair addresses and hashes never establish
equality. Completed ground memo entries key on both term IDs; template memos
also depend on clause and binding environment. An in-progress or interrupted
comparison must never enter a completed memo.

Decode with explicit cursors and row indexes instead of repeatedly scanning
linked lists or copying input bytes into pairs. Comparison and substitution use
explicit bounded worklists to preserve DAG sharing, avoiding exponential blowup
on separately encoded shared trees. The historical subject includes byte lists
with 47,756- and 8,575-element spines, so Gamma's syntax and call-depth limits
must not cap logical term depth.

The implementation must document concrete, adjustable limits before accepting
proofs: request and table sizes, arity, depth, live worklists, memos, cumulative
work, cumulative pair allocation, and output. Dropping an immutable worklist
does not free Gamma pairs. Charge allocations across the entire request
(indexes, helpers, comparisons, substitutions) and leave space to write an
explicit refusal. Validate counts before loops and check resource limits before
doing work. Outer traps, timeouts, and evaluator failures are never checker
verdicts.

The 130 MiB request limit was sized for the measured complete encoding
certificate rather than these small examples. Adjusting private limits never
weakens the owner root or adds trusted arithmetic. Keeping each rule still
depends on actual use and mutation tests in that complete certificate.

## Decoder and checker acceptance controls

Layout tests must reject truncated or high-bit words, record overflows, unknown
tags, wrong counts, extra fields, and trailing section bytes. Formation tests
cover uninhabited sorts, wrong arity or sort, cross-clause or unbound variables,
missing or duplicate cases, forward calls, and nondecreasing self-calls,
including errors in unused rows.

Ground-term tests cover zero, forward, cyclic, and cross-owner references,
variable tags in ground tables, deep spines, and separately encoded shared DAGs.
Proof tests cover every rule's valid and corrupted premises, unmatched clauses,
wrong substitutions, wrong final roots, and errors after valid prefixes. Every
resource limit needs exact and adjacent boundary tests with no acceptance on
exhaustion. These are full-checker requirements, not a claim of completed
semantic runs. Outer and layout gates verify only their physical contracts; the
formation gate verifies theory formation; the ground gate validates terms and
root sorts without checking equality; the comparison gate separates structural
equality from theory equality and tests session exhaustion without checking
proof rows; the substitution gate tests single unfoldings and cumulative work
without checking proof tables or the owner root; and the checking gate tests
full generic derivations and the final root without authenticating an artifact's
theory or proposition.

### Hand-worked field-layout example

These three sections define one sort with constructors `zero` and `next`, and
nonrecursive function `identity(x) = x` (names are explanatory only). Each
integer is one encoded word; `record(...)` expands as defined above, and table
counts are explicit:

```text
"GTH1", 1, 2,
  record(1, 0),
  record(1, 1, 1),
  1, record(1, 1, 1, 0, 0, 1,
       record(0, 1, record(0, 0), 1))

"GPR1", 3,
  record(1, 1, 0),
  record(1, 2, 1, 1),
  record(2, 1, 1, 2),
  3, 2

"GCE1", 0, 1,
  record(5, 3, 2, 1)
```

Clause and function payloads are 6 and 13 words; section sizes are 100, 72, and
32 bytes, giving a 228-byte request. The root claims
`identity(next(zero)) = next(zero)`, and the single unfolding row binds slot 0
to owner term 2. Formation and ground gates validate this theory and its ground
terms without checking the proof row; the substitution gate checks the unfolding
alone; the checking gate verifies the proof row and final root. None of them
replaces the complete Beta encoding certificate.
