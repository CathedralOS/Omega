# Retained Delta syntax

[parse.gamma](parse.gamma) parses balanced source forms.
[grammar.gamma](grammar.gamma) checks grammatical roles and returns the same
program on success. Neither phase resolves names or types, checks duplicates,
or writes output.

## Representation

[nodes.gamma](nodes.gamma) defines the node layout and accessors:

```text
node    = (pair start (pair after (pair child-count children)))
program = (pair top-count top-nodes)
```

`start` and `after` are exact source byte offsets (`after` exclusive). An atom
has child-count `-1` and children `0`. A list has a nonnegative count and an
ordered pair spine of child nodes. The program uses the same counted spine for
top-level forms. Counts control every projection; no branch or integer check
inspects pair addresses. Names stay as exact source spans, never copied strings
or hashes.

The parser runs a single tail-recursive loop with an explicit immutable stack.
Each frame holds the opening offset, parent count, reversed parent children,
and previous stack. Closing a list reverses its children into source order once
and attaches the completed node to its parent, so deep nesting never grows
Gamma call depth.

## Syntax storage

Parsing and grammar share a 114,294,752-byte syntax budget in profile 1, and
4,294,967,296 bytes in ConstructionBytesV1 (as the Omega compiler closure grew
past 1 GiB of parse storage, up from the earlier 650,801,080-byte frozen snapshot).
[Provision](storage.gamma) · [Measured program](../../../../../../tests/bootstrap/independent/epsilon/WIDE_OUTPUT.md)
This budget charges actual syntax objects at the Gamma evaluator's 40 bytes per
immutable pair, not a historical 32-byte typed-syntax row.

Usage is cumulative because the evaluator does not reclaim popped frames or
discarded reversed spines. A running byte count travels through parsing and
grammar; leaving a scope never reduces it. The parser returns a private
`(program, used)` wrapper that grammar consumes before returning the plain
program to global collection. Phase results and that wrapper are not charged as
syntax objects. Catalogs, environments, lowering plans, normalization, and
output are tracked separately.

Each allocation group is checked before any pair in it is allocated:

| Parser operation | Pairs | Refusal coordinate |
| --- | ---: | --- |
| Open a list | 3 parser-frame pairs | Opening delimiter |
| Retain an atom | 3 node pairs + 1 reversed-spine cell | Atom start |
| Close a list | Child count ordered-spine cells + 3 node pairs + 1 parent-spine cell | Saved opening delimiter |
| Finish the program | Top-level count ordered-spine cells + 1 program root | Source extent |

Grammar charges 4 pairs per pending batch. A function's initial three batches
form one 12-pair group, and a `let`'s two batches form one 8-pair group; other
sites allocate one batch. Shape checks run before these allocations, and no
later role checks run after a refusal. Each group anchors at the construct it
schedules, or at the current child for a sibling sequence. Each completed
declaration passes its updated byte total to the next declaration.

Exceeding the budget returns halt/tag 2, resource code 7, source coordinate
space 1, the anchor coordinate above, the active profile's byte limit, and the
exact cumulative bytes requested for the whole group. At 40 bytes per pair,
exact equality with the limit is impossible (leaving 32 tail bytes in profile 1
and 16 in profile 2). Requested bytes are never rounded down or replaced with
`limit + 1`. All counts come from accepted source sizes or fixed object shapes
and fit Gamma's signed scalar range.

`syntax_reverse_nodes` is also called by lowering and normalization, but only
its parser calls are charged to this budget. This ledger tracks syntax pairs
explicitly; it does not query Gamma's heap or turn physical evaluator
exhaustion into DCOUT.

## Grammar and diagnostics

Source-byte validation and lexing finish before parsing. Complete balanced
parsing finishes before grammar checking, and grammar finishes before global
name collection. A later unmatched delimiter therefore wins over an earlier
grammar error; this is fixed phase order, not a global smallest-offset sort.

The parser reports stray closing parentheses and unexpected EOF with syntax
code 4. Grammar anchors an invalid node at its start, a missing required child
at the enclosing closing parenthesis, and an extra child at that child's start.
A program with no functions reports EOF. Within a declaration, outer shape
checks run before queued children, and queued roles run in source order before
the next declaration.

Grammar drives a counted pending-work spine instead of recursing on nested
expressions. Count and spine travel as separate arguments. A pending batch is
`(pair role (pair depth (pair remaining (pair nodes rest))))`, where `nodes`
reuses the parser's ordered child spine. The current role runs immediately;
only pending siblings or later roles allocate frames. Passing roles tail-call
the next work directly without building `Complete(work)` wrappers, replacement
work wrappers, or reversed child lists. Shape checks return a private scalar:
`-1` on success, or the exact error offset. Only a finished declaration returns
a phase result to the program loop; the public grammar entry returns the
original program or its failure.

Atom-role checks also return scalar success or an error offset to the match-arm
handler. A bare or one-child parenthesized constructor pattern finishes its
name check and tail-enters the arm body directly without allocating a
pending-body frame; wider patterns use the binder worklist. This direct path
still runs the normal expression-role dispatcher and depth check, preserving
grammar rules and error order.

Nonexpression roles use depth 0. A function body starts at expression level 1,
and each expression child (including atoms) adds 1. Match arm bodies take the
enclosing match's level plus 1, without counting arm or pattern wrappers.
Declarations, parameters, and patterns add no levels.

Before checking an expression's grammar, level 1,025 returns
`Incomplete(parse_depth)`: halt/tag 2, resource code 8, source space 1, the
expression's start offset, limit 1,024, and requested 1,025. Because balanced
parsing already finished, the node and any pending frames already exist when
depth is checked. Earlier pending grammar errors still run first, while the
depth limit beats a grammar error inside the over-limit node itself.

| Owner | Roles |
| --- | --- |
| [work.gamma](grammar/work.gamma) | Worklist operations; value-name, nominal-name, and type atoms |
| [declarations.gamma](grammar/declarations.gamma) | Program order, data/function shapes, parameter lists and parameters, constructor declarations |
| [expressions.gamma](grammar/expressions.gamma) | Expression atoms, heads, `if`, annotated `let`, `match`, and applications |
| [patterns.gamma](grammar/patterns.gamma) | Two-child match arms and constructor patterns |

Names follow the grammar's case and reserved-word rules. Type atoms accept
`Int`, `Bytes`, or any valid uppercase name; checking whether a named type
exists happens later. Pattern binders are checked as names only, without
conflict or payload checks.

Calls to functions, constructors, arithmetic operators, `eq`, `lt`, and the
`bytes_*` builtins allow arbitrary argument counts during grammar checking.
Arity checks belong to body type checking and do not become syntax code 4. Bare
arithmetic tokens are not valid expression atoms. Constructor patterns likewise
keep their authored binder counts for later arity checks.

## Consumers and remaining work

Downstream phases consume the retained syntax tree directly:

- Global collection walks declaration and constructor nodes, recording exact
  source owners, counts, and declaration-order tags. Raw function rows keep
  their parsed function node.
- Declaration resolution checks retained parameter, result-type, and
  constructor-field nodes against the completed global catalog. Unknown
  declaration types report code 11 at the node start; duplicate parameters
  report code 9 at the later name. Declarations, constructors, and fields are
  visited in authored order: each parameter checks name conflicts before its
  type annotation, all parameters precede the result type, and all declarations
  precede body checking.
- Body checking walks retained expression and pattern children with explicit
  tail-called continuations instead of recursive source walks. It starts from
  each function's parameter environment and keeps immutable local scopes across
  disjoint branches. Constructor metadata stores ordered resolved field types,
  so calls and patterns never rescan payload annotations.
- Lowering walks retained declarations, expressions, and patterns with explicit
  continuations and builds an expanded Gamma plan carrying binding IDs and
  expression-list heights. Atom spans supply authored names and numeric text;
  emission prints that plan without repeating Delta lowering rules.

The [emitter](../../emission/README.md) runs only after all static checks pass,
as required by the
[completed preflight contract](../../../../LANGUAGE.md#compilation-requirements).
The Gamma evaluator caps generated function bodies at 255 nested lists, while
lowering can add wrapper lists; the separate
[normalization pass](../../normalization/README.md) reads the recorded heights
and extracts over-height fragments into helpers. That transform does not by
itself close helper-count, runtime-context, storage, or compiler-owned
resource/internal boundaries, and a `parse_depth` refusal is not evidence of
those later limits.

The [boundary contract](../../boundary/README.md#body-traversal-and-coordinates)
defines body diagnostic order and coordinates: declaration parameters check
conflicts before annotations, body `let` checks its annotation before conflicts
and checks its initializer in the outer scope, calls check expected arguments
in order, and matches check exhaustiveness only after every arm passes.

Grammar also finishes before global collection's `function_rows` limit (32,768
fresh authored functions, with duplicate lookup before limit checks). That
counter excludes syntax nodes and generated Gamma helpers, and its refusal is
neither a syntax error nor a syntax-storage refusal.

The parser stack and grammar worklist allocate ordinary Gamma pairs in the
evaluator's non-reclaiming arena. The 1,024-level `parse_depth` limit is a
compiler-profile setting, not a Delta language limit or Gamma primitive.
Physical evaluator exhaustion stays an evaluator failure; neither depth
accounting nor the syntax-storage ledger translates it into DCOUT or covers
later compiler phases.
