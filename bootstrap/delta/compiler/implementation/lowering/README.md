# Checked Delta to expanded Gamma

Start at [program.gamma](program.gamma). After profile validation, it walks the
checked program and resolved catalogs to build every function definition in
authored order. Data declarations only decide whether to add the shared
projection helper; Delta types are erased. No lowering code writes output. The
result is an [expanded Gamma program](../representation/README.md).

[expressions.gamma](expressions.gamma) runs the shared visit/resume loop.
Submodules handle bindings, calls, constructors, checked arithmetic, and
matches, relying on earlier grammar, name, arity, and type checks instead of
rechecking them.

## Continuations and binding custody

The shared loop uses:

```text
lowering_visit(node, locals, depth, frames, globals)
lowering_resume(value, depth, frames, globals)
frame = (pair kind (pair payload previous))
```

The resumed value is an expanded Gamma expression. `depth` counts pending
compiler work, not source depth or generated expression height. Resume pops one
frame before dispatch and passes the decremented depth and remaining stack to
the handler. Frame payloads hold completed child expressions and the local
environment for the next child. Counts govern pair-spine projections.

[bindings.gamma](bindings.gamma) reuses the exact-name trie to map names to
Gamma binding atoms instead of types. Immutable snapshots keep lexical scopes
separate; only parameters also keep a declaration-order spine. A `let`
initializer lowers in the outer environment, while its body sees the new
binding atom. Parameter and pattern references reuse their binding atoms.
Lowering lookup adds no new conflict or type checks after type checking.

## Concept ownership

Call arguments and constructor fields lower left to right before building the
enclosing Gamma expression. Checked arithmetic binds each operand once before
building its overflow guard, sharing generated marker and coordinate IDs across
the guard's references.

[matches.gamma](matches.gamma) lowers the subject and arm bodies.
[matches/arms.gamma](matches/arms.gamma) keeps authored arm order, builds tag
tests, and emits the final exhaustive fallback.
[matches/bindings.gamma](matches/bindings.gamma) builds pattern bindings and
payload projections. The subject is evaluated once into a generated binding;
arm bodies run through the shared continuation loop. Constructor metadata
supplies representation shapes and tags.

### Wide payload projections

Patterns with up to 256 fields keep inline `first`/`second` projection chains,
each at most 255 Gamma expression lists deep. Wider patterns call one shared
generated Gamma function, `$dp(payload, index)`, which tail-recursively applies
`second` until `index` reaches 0. Nonfinal fields take `first` of that tail; the
final field is the tail itself. Because indices run `0..arity-1` on an
already-checked product, every `second` sees a pair. The helper allocates no
product nodes and preserves field order, pair identity, and trap behavior. Its
loop is tail-recursive, though each field initializer's call into `$dp` still
uses one normal runtime call context.

Because data declarations precede functions, `program.gamma` installs `$dp`
once when it sees the first constructor with more than 256 fields (so the
definition count starts at 0 or 1). All later wide constructors share it across
types; an unused wide constructor still keeps that small definition to avoid an
extra usage pass. `$dp` has two parameters and a height-3 body, and its
reserved name cannot collide with renamed functions or `$hN` helpers. It is
ordinary Gamma, not a new primitive, adapter, or language level.

Using `$dp` avoids building and printing quadratic projection chains for wide
patterns. It does not change product layout or make projecting all `k` fields
subquadratic at runtime, since each call still walks its prefix. Enclosing
binding chains and wide constructor products still go through height
normalization. Programs whose constructors all have at most 256 fields produce
identical plans and output.

Calls, lets, products, and guards are ordinary Gamma plan nodes. Their
constructors compute expanded expression-list heights (including generated
wrappers) and cache exact serialized byte counts via the serializer's
count-only helpers, so serialization needs no knowledge of Delta constructors,
patterns, arithmetic, or local scopes.

## Traversal and rebuild pairs

This audit charges every pair lowering allocates to a retained-source
occurrence, matching the
[normalization audit](../normalization/README.md#traversal-and-rebuild-pairs).
Fixed constructor costs: `gamma_node` is 4 pairs plus any payload pair,
`gamma_call`/`gamma_let` add 2, `gamma_word` and `gamma_generated` cost 5,
`gamma_first`/`gamma_second` cost 12, `gamma_pair`/`gamma_eq`/`gamma_lt` cost
13, `gamma_if` costs 14, `gamma_trap` costs 21, `gamma_definition` costs 3, and
`gamma_program` costs 1. Lookups and `lowering_bind` inserts are charged in the
[name-trie audit](../checking/names/README.md#pair-accounting); `N`, `S`, `V`,
`W_n`, `E_n`, and `Q` are defined in the
[checking audit](../checking/README.md#traversal-and-rebuild-pairs).

| Site | Pairs | Charged per |
| --- | ---: | --- |
| Kind-1 remaining-argument frame + payload | 6 | lowered argument edge |
| Argument result cell + ordered-spine reversal | 2 | lowered argument edge |
| Ordinary `gamma_call` + head atom (`gamma_literal`/`gamma_function`/`gamma_word`) | <=11 | call-like node (application, `if`, `eq`, `lt`, `/`, `%`, builtin) |
| Constructor tag + outer `pair` + product spine/reversal | <=21 + 14*a | constructor atom or application with `a` fields |
| Checked-arithmetic template (3 generated atoms, head literal, operation call, guard, 3 lets) | <=178 | `+`/`-`/`*` node |
| Literal / local-reference / constructor atom | <=21 | atom occurrence |
| `let` binder atom + kind-2 and kind-3 frames + `gamma_let` | 17 | `let` node |
| `match` kind-5 frame + generated context atoms | <=22 | `match` node |
| Kind-6 arm frame + match-state payload + bound/reversed rows | 13 | match arm |
| Arm-selector `eq`/`if`/tag chain | 31 | non-final match arm |
| Payload unwrap (`first`/`second` + at most three lets) | <=42 | `match` node |
| Pattern-binder atom + binding row | 6 | pattern binder |
| Field projection (inline `first`/`second` pair or `$dp` call) | <=29 | pattern binder |
| `gamma_let` projection wrapper | 6 | pattern binder |
| Parameter atom + declaration-order cell + parameter spine reversal | 6 | parameter |
| Function name atom + definition record | 7 | function |
| Parameter-list carrier `(pair locals reversed)` | 1 | function |
| Program definition cell + ordered-definition reversal | 2 | function |
| Program root + outcome | 2 | compilation |
| Shared `$dp` definition + its program cell | <=89 | compilation with a wide constructor |
| Local/constructor lookups and binder inserts | name-event terms | per lookup / bound name |

Per-construct totals: a call-like node with `a` lowered arguments allocates
`8*a + 11` pairs; a constructor application `22*a + 21`; an arithmetic node
194; a `let` 17; a `match` at most `64 + 44*U + 41*B`; a function `9 + 6*P_f`;
and the program `F + 2` plus at most 89 for `$dp`. Since disjoint node classes
sum to at most `S` and constructor-field edges `Ce <= A` sit inside the `A`
argument edges:

```text
nonliteral lowering site pairs
  <= 21*At + 11*K + 21*Ca + 14*Ce + 178*R + 17*L + 64*M + 44*U + 41*B
    + 10*F + 6*P + 8*A + 91
  <= 178*S + 22*S + 91
  <= 200*S + 91
```

Here `At`, `K`, `Ca`, `R`, `L`, `M`, `U`, `B`, `F`, and `P` count atom,
non-constructor call, constructor-application, arithmetic, `let`, `match`, arm,
pattern-binder, function, and parameter nodes.

### Plan size handed to normalization

These same sites build the `G` plan-node occurrences that the
[normalizer](../normalization/README.md#traversal-and-rebuild-pairs) traverses.
Counting all node-producing rows (atoms, binding atoms, calls, lets, products,
arithmetic templates, match contexts, selector chains, projections, wrapper
lets, parameters, and `$dp`) gives the deliberately loose bound:

```text
G_base <= 40*S + 15
```

Adding byte-literal expansion below gives
`G <= 40*S + 15 + 5*Decoded + 2*Literals`, reducing the normalizer's
`45*G + 7*F + 1` term to source size. Capture merges are bounded separately in
the normalization audit.

## Remaining boundaries

Lowering returns the expanded, pre-normalization plan so the private
lowering-height diagnostic can inspect original heights (including those above
255). Normal compilation passes the plan to
[normalization](../normalization/README.md) before emission, keeping body-depth
rewriting separate from Delta lowering rules.

Plan and continuation pairs use the evaluator's finite immutable arena. The
[traversal-and-rebuild accounting](#traversal-and-rebuild-pairs) above charges
each pair to a source node and bounds plan size `G`. Whole-compiler profile-1
arena containment (including byte literals) is proved in the
[execution-storage audit](../boundary/execution_storage.md#cumulative-pair-containment)
(`<= 3,092,641,319 < 3,422,447,206` pairs). Generated-program admission limits
(function count via the 8-byte-per-declaration payload bound, body list depth,
and static environments) are proved in the
[normalization audit](../normalization/README.md#remaining-resources). A
generated program's runtime contexts and heap remain its own execution limits,
not compiler failures. Exact checking and execution outputs remain regression
checks.

### Byte-literal lowering

Byte literals lower to existing `Bytes` constructors rather than a new Gamma
node or runtime type. Lexing already validates quotes, escapes, and token
boundaries; lowering reads only the retained span. Empty literals lower to
`bytes_empty`. Nonempty literals decode into an ordered byte spine and build a
balanced binary tree of `bytes_single` leaves and `bytes_concat` internal
nodes. Each recursive call returns the remaining unconsumed spine, so no
subtree rescans earlier bytes.

For a literal of `p > 0` decoded bytes, decoding and reversal take `2*p + 1`
pairs, leaves take at most 16 pairs, internal concatenations take at most 13,
and each tree result takes 1 wrapper pair. Conservatively charging `34*p + 12`
pairs and `5*p + 2` plan nodes per literal keeps literal expansion visible to
resource accounting. Across total decoded bytes `Decoded` and literal count
`Literals`, this adds `33*Decoded + 12*Literals` (conservatively
`34*Decoded + 12*Literals`) lowering pairs and `5*Decoded + 2*Literals` plan
nodes; combined with normalization and capture, all byte-literal pairs total at
most `70*N_lit`, closed for profile 1 in
[`execution_storage.md`](../boundary/execution_storage.md#cumulative-pair-containment).

Profile-1 source is at most 4,194,304 bytes, and decoded length cannot exceed
source span. Each non-tail tree child handles at most `ceil(p/2)` bytes, adding
at most 22 recursive levels. Decode and spine reversal are tail-recursive.
Literal trees finish before normalization and capture sorting start, so those
recursive phases never stack on top of each other.
