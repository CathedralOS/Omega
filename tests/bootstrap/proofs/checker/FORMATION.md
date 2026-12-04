# Conservative theory formation

[Inner format](FORMAT.md) | [Layout](LAYOUT.md) | [Soundness argument](FORMATION.md#conservative-definition-soundness)

`form_derivation_theory()` checks the owner-supplied constructor and function
definitions after layout checking passes. It does not check ground-term tables,
proof rows, or root equality. A valid formed theory does not mean a proof is
accepted or that the definitions faithfully model Beta.

## Admission and private provision

Call `admit_derivation_layout()` first and pass any failure through unchanged.
Only tag 3 allows reading theory fields without repeating layout checks. The
sort count `S` at offset 28 must be positive: zero fails with rejection code 7
at offset 28, and counts above 65,536 fail with resource code 2 `theory_sorts`,
offset 28, limit 65,536, and the requested count.

Before building indexes, scan the constructor and function tables to compute a
work estimate. Let `C` and `F` be their counts, `A` the sum of constructor
arities, and `W` the theory payload word count after the four magic bytes:

```text
E = (S + 1) * (C + A) + F * C + 4 * W + S
```

If `E` exceeds 8,388,608, fail with resource code 3 `formation_work_bound`,
offset 28, limit 8,388,608, and exact estimate `E`. Equality passes. This
preflight runs before semantic signature checks and bounds major row/field
passes: inhabitation loops, constructor scans for case definitions, indexing and
validation passes, and a final sort check. Each visit may perform bounded index
lookups; `E` does not count Gamma or Alpha instructions, wall time, or every
tree-descent step.

Raw request size bounds `W`, `C`, `F`, and `A` below 2^26, the `4W` term keeps
`W <= 2^21` regardless of request size, and the sort check caps `S` at 2^16. The
full estimate fits signed 64-bit arithmetic even when it exceeds the limit, so
estimates never wrap or truncate. These limits are adjustable implementation
choices, not restrictions on conservative definitions. The full Beta certificate
still needs suitable end-to-end budgets before acceptance.

## Deterministic semantic checks

After the preflight, build immutable indexes for the constructor and function
records. Check all constructor signatures in declaration order, then all
function signatures in declaration order. Within each signature, check the
result sort first and then argument sorts in field order. Every sort reference
must fall in `1..S`; any failure reports that field's offset. Signature checks
finish before inhabitation and clause checking begin.

### Finite constructor inhabitants

Start with all sorts unmarked. In constructor order, mark a constructor's result
sort whenever all its argument sorts are already marked; nullary constructors
mark their sort on the first pass. Marks become visible immediately within the
same pass. Repeat while a pass adds at least one mark and unmarked sorts remain
(at most `S` marks and `S+1` passes). If a pass adds no mark while an unmarked
sort remains, reject at offset 28 (the sort-count field). Recursive constructors
alone cannot prove a finite inhabitant. No equality axioms are added.

### Clauses and template scopes

Check functions in declaration order. For mode 0, require selected argument
zero, exactly one clause, and constructor zero in that clause; failures report
the selected-argument, clause-count, and clause-constructor fields,
respectively. For mode 1, require the selected argument index to be below the
function arity, failing at the selected-argument field. Scan the constructor
table once in ID order, consuming one clause for each constructor returning the
selected sort and checking that clause before continuing. Missing clauses fail
at the clause-count field; wrong constructor IDs fail at that clause's
constructor field. Any extra clause after the scan finishes fails at its
constructor field. Earlier clause errors therefore take priority over later
missing or extra cases.

Each clause must have a nonempty local template table; an empty table fails at
its count field. Check every template row in order, including rows unused by the
body. Variable slots use FORMAT's implicit environment: other arguments keep
their zero-based slots, the selected argument is unbound, and constructor
children take slots starting at the function arity. Unbound slots fail at the
slot field.

For each application, check the symbol reference, function-order rule, exact
arity, and children in argument order. Wrong arity fails at the argument-count
field. Each child must be a positive reference strictly below the current
template row, with an inferred sort matching the declared argument sort; either
error fails at that child-reference field. Checked row sorts come from the bound
slot or symbol signature, never unchecked annotations or expanded terms.
Duplicate rows are allowed.

Calling a function above the current function fails at the symbol field. Direct
self-calls also fail there in mode 0. In mode 1, after all arguments pass, the
selected argument of a self-call must be a variable row naming an unchanged
immediate constructor-child slot (its sort was already checked against the
selected parameter sort). Computed expressions, reconstructed parents,
unselected parameters, and the matched-parent slot cannot prove decrease and
fail at the selected child-reference field. A smaller row ID alone does not
prove termination.

Finally, the body reference must name a row in this clause's template table and
have the function's result sort; either failure reports the body-reference
field. No later function, other clause, ground term, or proof row can supply a
variable binding, premise, or template reference.

All semantic failures return tag 1, code 7 `theory_formation`, the failing
request offset, and zero for limit and requested. No partial formed state
escapes on failure. Resource failures return tag 2 with the fields above.

## Indexed representation and containment

A row index is `(pair count tree)`. Nonempty trees balance by splitting `count`
into `floor(count/2)` left rows and the remaining right rows. Leaves store
scalar record-start offsets; internal nodes store pairs of child trees. An empty
index uses scalar tree zero. Lookup validates the scalar row ID before
descending and never tests Gamma pair references as integers.

Build each index once from the sequential records; the builder returns a tree
and the next cursor. A nonempty `n`-row index allocates `3n-2` pairs plus one
wrapper pair; an empty index allocates two. Lookups allocate nothing and follow
at most 21 tree edges under the request cap. Clause-local template indexes
become unreachable after checking, but their allocations still count.

Sort marks use a sparse immutable balanced tree over `1..S`, with shared
`Empty=(pair 0 0)`, shared `True=(pair 1 0)`, and internal nodes
`(pair 1 (pair left right))`. Always inspect scalar tags and the known range
before projecting children; never compare a pair with scalar zero. Each sort
flips from absent to present at most once, copying at most 16 internal nodes
(two pairs each) and reusing the shared true leaf. Bounded native recursion
handles updates without allocated rebuild frames. Both shared constants sit in
the fixed allocation allowance.

Cumulative allocation must stay below `8W + 32S + 128` pairs, covering indexes,
clause state, pass results, and final outcomes (under 18,874,496 pairs for
admitted sizes, within the 3,387,293,850-pair Gamma arena). Scalar field checks
must not allocate a tuple per visit. Balanced-tree recursion stays logarithmic;
row, argument, constructor, and pass scans are tail calls. The
[complete generic checking ledger](CHECKING.md#complete-generic-execution-provision)
and [ground-term stage](GROUND.md#work-allocation-and-depth) add later
allocations cumulatively without resetting this count.

Let `T` be total template rows, `K` total clauses, and `M` newly marked sorts.
Index building uses at most `3(C+F+T)+4` pairs (only the two global indexes can
be empty because empty template tables reject before building). Function and
clause contexts use `2F+2K`, pass wrappers at most `M+1 <= C+1`, and mark paths
at most `32M <= 32S`. Shared constants, retained layout/context, and the final
outcome add 11 pairs, giving at most `4C+5F+3T+2K+32S+16`. Since the wire layout
satisfies `W >= 3C+6F+3T+4K`, actual allocation is at most `2W+32S+16`, well
below the allowance. Unreachable pairs still count because Gamma does not
reclaim memory during evaluation.

## Conservative-definition soundness

Constructor sorts represent freely generated finite trees. Finite inhabitation
guarantees every sort has a value. Complete, disjoint constructor cases and
sorted linear pattern variables make every function single-valued. Calls to
earlier functions decrease definition order, and direct self-calls decrease the
selected tree by passing an unchanged immediate child; this lexicographic
measure proves totality. New functions therefore extend the free constructor
model conservatively without equating distinct constructors. Acyclic term tables
alone do not prove termination. The calculus contains no equality axioms,
assumptions, binders, higher-order terms, mutual recursion, or unchecked
recursive equations.

## Private formed outcome

Success returns `(pair 4 payload)`, where payload is
`(pair frame (pair S (pair constructors functions)))`. `frame` keeps the three
section ends from layout checking, and the two indexes hold all constructor and
function record offsets. Accessors are `formed_frame`, `formed_sort_count`,
`formed_constructors`, and `formed_functions`; `formation_index_count` reads an
index size, and `formation_index_lookup` returns scalar zero for invalid IDs
before descending. This structure is private to the checker source and does not
authenticate an artifact.

The diagnostic entry writes tag 4 followed by the three section ends and `S,C,F`
as little-endian u64 words. Failures write their tag and four u64 fields so
large work estimates fit without truncation. Exit status zero means only that
the diagnostic output was written. No production proof-accepting `main` exists.
