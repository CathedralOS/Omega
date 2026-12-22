# Epsilon v1 language contract

Epsilon is the small compiler-host language used to write the first full Omega
compiler, `D`. Its syntax resembles Omega, but its semantics are independent and
fully specified here. No Omega document, compiler implementation, old source
file, or accepted program can amend this specification.

Epsilon v1 has finite nominal data, fixed storage, checked scalar math,
deterministic state-machine control, and one sealed byte-I/O capability. It has
no packages, heap, proof language, dependent types, or ambient host services.

## 1. Source and judgments

The compiler receives an Epsilon source closure as one finite byte sequence.
Package resolution and file collection happen beforehand: the caller records
each file's stable ID, byte length, and SHA-256 hash, then concatenates the
files in stable ID order. File paths are for diagnostics only, not Epsilon names
or namespaces.

Epsilon defines two semantic functions:

```text
CheckEpsilon(source)
  -> Accepted(program)
   | Reject(reason, packed_offset)

RunEpsilon(program, stdin)
  -> Exit(code, stdout)
   | Trap(kind, stdout_prefix)
   | Diverges(stdout_prefixes)
```

`Reject` happens during static checking before execution starts. `Exit`, `Trap`,
and `Diverges` are runtime outcomes. `stdout` and `stdout_prefix` are exact byte
sequences; `stdout_prefixes` is the ordered trace of finite prefixes written by
a nonterminating run. Divergence means actual infinite execution, not hitting an
evaluator step limit.

`Incomplete` and `InternalFailure` are compiler or evaluator outcomes, never
Epsilon program results; they grant no acceptance and publish no partial output.
Because Epsilon v1 has no implicit allocation, it has no language-level
`Exhausted` result.

## 2. Source bytes and tokens

Epsilon source accepts only the closed textual-ASCII byte set:

```text
HT (0x09), LF (0x0A), CR (0x0D), and printable ASCII (0x20..0x7E)
```

Any other byte fails before tokenization at its packed byte offset. Epsilon
performs no encoding conversion, Unicode normalization, locale checks, or
newline rewriting.

Space, tab, CR, and LF are whitespace. A `//` comment runs to the next CR, LF,
or end of input. Identifiers match `[A-Za-z_][A-Za-z0-9_]*`. Decimal digits are
`0` through `9`.

Character literals denote one byte and allow any printable ASCII character
except quote or backslash. String literals denote immutable byte sequences with
the same character set. Both allow only these escapes:

```text
\n  \r  \t  \"  \\  \xHH
```

`HH` is exactly two ASCII hex digits. Any other escape rejects. Unterminated
character or string literals report their opening quote offset.

Reserved words are:

```text
boundary trait data case machine transition
let return assert true false self mutable i32 u8 never
```

There are no contextual keywords: `use`, `in`, `requires`, `ensures`,
`terminates`, `by`, `min`, and `max` are ordinary identifiers.

## 3. Grammar

`?`, `*`, and `+` have standard EBNF meanings; punctuation is literal. A
machine without a return type is resultless.

```text
program        := declaration+
declaration    := boundary_decl | data_decl | machine_decl

boundary_decl  := "boundary" "trait" IDENT "{" boundary_machine* "}"
boundary_machine
               := "machine" IDENT "(" parameters? ")" return_type? ";"

data_decl      := "data" IDENT "{" data_member* "}"
data_member    := IDENT ":" type ";"
                | "case" IDENT payload? ";"
payload        := "(" parameters? ")"

machine_decl   := "machine" IDENT "(" parameters? ")"
                  return_type? machine_body
                | "machine" IDENT "::" IDENT "(" receiver
                  ("," parameters)? ")"
                  return_type? machine_body
receiver       := "&" "mut" "self"
parameters     := parameter ("," parameter)*
parameter      := IDENT ":" type
return_type    := "->" type

type           := "i32" | "u8" | "never" | IDENT
                | "[" type ";" NAT "]"
                | "&" "[" type "]"

machine_body   := "{" statement* terminal? state_decl* "}"
state_decl     := "machine" IDENT "(" parameters? ")" state_body
state_body     := "{" statement* terminal? "}"

statement      := "let" IDENT ":" type "=" expression ";"
                | place "=" expression ";"
                | call ";"
                | "assert" expression ";"

terminal       := transition
                | "return" expression? ";"

transition     := "transition" expression "{" transition_body "}"
transition_body
               := nonwildcard_arm+ wildcard_arm? | wildcard_arm
nonwildcard_arm
               := nonwildcard_pattern "->" continuation
wildcard_arm   := "_" "->" continuation
nonwildcard_pattern
               := INT | CHAR | "true" | "false"
                | IDENT "::" IDENT binder?
binder         := "{" (IDENT ("," IDENT)*)? "}"
continuation   := expression
                | "{" "}"

place          := postfix_expression
call           := postfix_expression
arguments      := expression ("," expression)*

expression     := logical_or
logical_or     := logical_and ("||" logical_and)*
logical_and    := bit_or ("&&" bit_or)*
bit_or         := bit_xor ("|" bit_xor)*
bit_xor        := bit_and ("^" bit_and)*
bit_and        := equality ("&" equality)*
equality       := comparison (("==" | "!=") comparison)*
comparison     := shift (("<" | "<=" | ">" | ">=") shift)*
shift          := additive (("<<" | ">>") additive)*
additive       := multiplicative (("+" | "+%" | "-") multiplicative)*
multiplicative := unary (("*" | "/" | "%") unary)*
unary          := "-" unary | postfix_expression
postfix_expression
               := primary postfix_suffix*
postfix_suffix := "." IDENT
                | "(" arguments? ")"
                | "[" expression "]"
                | "[" expression? ".." expression? "]"
primary        := INT | CHAR | STRING | "true" | "false" | "self" | IDENT
                | IDENT "::" IDENT ("(" arguments? ")")?
                | "(" expression ")"
```

`NAT` is an unsigned nonempty decimal integer. `INT` is a nonempty decimal token
without a sign; unary `-` is separate. The literal `2147483648` is valid only as
`-2147483648`; every other `INT` must fit in nonnegative `i32`. Binary operators
associate left; postfix and unary bind tighter than all binary operators.

Every owner-qualified data machine must start with `@mutable self`; receiverless
qualified machines are invalid. An unqualified machine accepts only ordinary
parameters, so `&` in its parameter list rejects as `UnexpectedToken` at `&`.
Conversely, `)` or an ordinary parameter where a qualified machine expects a
receiver rejects as `UnexpectedToken` at that token.

In `machine Buffer::clear(@mutable self)`, the first input is the mutable
`Buffer` receiver. `self` is a reserved binding with the owner's nominal type
and assignable place; it stays in scope inside all states of that machine and
lowers directly to the receiver rather than a copy. The parser lowers `self`
through the ordinary local-lookup path with its source span, so using `self`
outside a receiver machine reports `UnknownName`.

Every machine call requires parentheses, including `()` for zero arguments.
Owner-qualified data machines are called only with receiver syntax
(`buffer.clear()`). For a data type, `Owner::name` and `Owner::name(...)` are
always sum constructors, never static machine calls.

The checker classifies postfix expressions using their resolved declarations. A
`place` consists solely of field and single-index accesses rooted at `self`, a
parameter, or a local. A `call` must end in a resolved machine invocation.
Slices, `.len`, `.as_slice`, constructors, and calls are never assignable
places. Inside a transition, a continuation is a state transfer, a complete
expression result, or `{}`. State transfers always require parentheses (`()` for
zero parameters); a bare state name, a bare machine name, or an ambiguous
state/machine name all reject as `InvalidControlTarget` at the continuation's
first byte.

Epsilon has no `use` statements, attributes, domains, range types, contracts,
`terminates by` clauses, special result bindings, saturating operators,
generics, or modules.

## 4. Names, types, and closure checking

Checking runs in two whole-closure passes after parsing. First, a scoped name
census collects all type owners, machines, boundary members, fields/cases and
payload names, machine/state parameters, states, `let` bindings, and syntactic
transition payload binders. All duplicate errors happen in this pass, reporting
`DuplicateName` at the first byte of the globally earliest offending re-declaration.
Collection records names without making them visible early: a `let` is not in
scope inside its own initializer, and a transition binder is visible only in its
own arm.

The second pass checks types, owners, machines, calls, states, and bodies.
Top-level declarations and states within one machine may appear in any order
(states cannot nest inside states), so file packing order changes byte offsets
but never valid program behavior.

Syntax selects disjoint namespaces:

- boundary traits and `data` declarations share one type-owner namespace;
- machine identity is `(optional owner, machine name)`, so a type owner and an
  unqualified machine may share a name, and `parse` differs from `Parser::parse`;
- boundary members, record fields/sum cases, state names, and locals each use
  their own owner-local scope;
- a member name may match a local because `self.name` or `.name` is dot-qualified
  while bare `name` is local.

Boundary members are externally implemented capabilities, not source-defined
bodies. If a qualified machine's owner resolves to a boundary trait, it rejects
as `InvalidBoundary` at the declaration's first byte whether or not the member
exists (competing by smallest offset with `DuplicateName` in the same collection
pass). Duplicate signatures inside a boundary trait are `DuplicateName`.
Qualified machines on data types must be unique under that owner. If a boundary
and a `data` type collide, they report `DuplicateName` and qualified machines on
that ambiguous owner do not also emit `InvalidBoundary`.

One narrow exception protects entry diagnostics: when source defines a
`Main::main` candidate, duplicate `Main` or `Console` owners, duplicate `Console`
members, duplicate `Main.console` fields, and duplicate `Main::main`
declarations are handled by type formation's entry check and report
`InvalidEntry` instead of `DuplicateName`. Unrelated duplicates still report
normally, and if no `Main::main` exists, normal census rules apply.

A sum case and a receiver machine on the same `data` type may share a name:
`Owner::name(...)` selects the case, while `value.name(...)` selects the
receiver machine regardless of arity or expected type. Fields and cases still
cannot collide within a `data` declaration.

Active locals cannot be shadowed. Machine parameters stay active across entry
and all states. State parameters are active only in that state. A `let`
initializer sees outer bindings and activates its own name only for subsequent
statements in that entry or state block. No state parameter or `let` may reuse
an active machine parameter, state parameter, or earlier `let`. Entry and
different state blocks have separate local scopes and may reuse names; locals do
not persist across state transfers except when passed as state arguments.

Transition payload binders must be unique within an arm and cannot shadow an
active machine parameter, state parameter, or `let`. They are visible only in
their arm's continuation; sibling arms may reuse names, and referencing another
arm's binder is `UnknownName`. Binders enter the name census even if the case is
unknown or has wrong arity, so fixing `DuplicateName` can later reveal
`ArityMismatch`. `DuplicatePattern` applies only to repeated selectors or cases,
never to binder names.

A `data` declaration is either:

- a record containing only named fields; or
- a sum containing only named cases with finite payload fields.

An empty `data` declaration is a zero-field record with one zero-initialized
value (never an empty sum). Mixing fields and cases rejects as `InvalidDataShape`
at the declaration name. Sum cases have zero-based declaration tags, and the
first case is the default zero-initialized variant. Map sums to external
integers with ordinary machines rather than inline discriminants.

Sum constructors are values. Epsilon v1 has no record literals: records start as
zero-initialized `Main` fields, nested fields, array elements, parameters, or
copies, then mutate via places. All non-capability parameters and returns pass
by value.

Every value type must be finite and nonrecursive; direct or indirect cycles
through records, sums, arrays, or payloads reject. With no heap or recursive
pointers, `D` stores dynamic structures in fixed arrays indexed by `i32` (for
example `[Node; CAPACITY]` with authored length `CAPACITY`, cursors, and overflow handling).

Array lengths require `NAT` in `1..2147483647`. Zero rejects as
`InvalidArrayLength` at the length literal. Negative tokens fail parsing;
numbers above `2147483647` fail as `IntegerLiteralOutOfRange`. Physical memory
limits of an evaluator profile never affect type validity.

`i32` is the scalar arithmetic type. `u8` is storage-only (fields, payloads,
arrays, byte views): reading `u8` zero-extends to `i32`, and storing checks
`0..255` at runtime or traps as `ByteRange`.

`never` is allowed only as a machine's outer return type; any other placement
rejects as `TypeMismatch` at `never`. Calls returning `never` cannot be bound or
assigned. As a semicolon-terminated statement, a `never` call ends normal
control flow for that block. A `-> never` machine allows no normal return or
falloff in entry or any state; it may only transfer state, diverge, or call
another `never` machine. Every block is checked even if unreachable. Any
statement or terminal after a `never` call rejects as `InvalidTerminal` at its
closing `;` or transition `}` (following state declarations are not successors).

`@[Element]` is an immutable bounded view allowed only in parameters and locals (and
passed downward). Storing a view in a field, payload, array, or return type
rejects as `EscapingView` at the outermost forbidden `&`, suppressing errors
nested inside that forbidden view. Views in valid parameter/local positions check
their element types normally.

Type formation checks placement, shape, recursion, and unknown types against the
complete name census and reports the smallest byte offset regardless of
traversal order or reason code. Its final step validates the entry shape before
body checking starts. A candidate is `(packed offset, rejection reason)`:
identical pairs merge, while two different reasons at the exact same offset are
a compiler bug (`InternalFailure`), never broken by reason-code order.

## 5. Entry and boundary

Every valid program declares this exact boundary trait:

```text
boundary trait Console {
    machine exit_process(return_code: i32) -> never;
    machine write_byte(value: i32);
    machine read_byte() -> i32;
    machine write_line(text: @[u8]);
}
```

No other boundary trait is allowed in v1. `Main` must be a record with exactly
one `console: Console` field plus any finite program fields. The entry machine
must be:

```text
machine Main::main(@mutable self)
```

`Console` is a sealed capability allowed only in `Main.console`. Any other use,
missing/duplicate field, or malformed entry rejects as `InvalidEntry` during
type formation (`InvalidBoundary` applies only to authored bodies on boundary
owners during name collection).

Type formation's entry check first looks for any authored `Main::main`
declaration. If none exists, it reports only `MissingEntry` at source extent
(omitting `Main` or `Console` adds no extra error). Once a `Main::main` exists,
every missing, duplicate, or malformed entry or support declaration reports
`InvalidEntry`—at the offending construct's first byte for authored defects, or
at source extent for missing components (which merge). The four `Console`
members may appear in any order and use any parameter names.

`Main::main` takes no extra parameters and returns nothing. Falling off the end
exits with code 0; nonzero exits call `self.console.exit_process(code)`. There
are no bare I/O functions or implicit receiver sugar.

The runtime supplies `Console` and sealed stdin. `read_byte` returns the next
byte in `0..255` or `-1` at EOF. `console.remaining_input` returns an immutable
`@[u8]` covering bytes from the current cursor to EOF without advancing the
cursor; later reads advance the cursor while earlier views keep their original
bounds and bytes, and EOF yields an empty view. Ordinary view rules apply, and
this field exists on `Console` automatically without being declared.
`write_byte` emits one byte and traps as `ByteRange` outside `0..255`.
`write_line` emits the view's bytes plus LF (byte 10). `exit_process` flushes
prior writes and exits with its exact `i32` code.

String literals have type `@[u8]` with immutable program-lifetime backing and
pass directly to `write_line`. Character literals have type `i32` with their
decoded byte value.

## 6. Storage and values

Epsilon has no heap, pointer arithmetic, filesystem, environment, clock,
network, threads, child processes, or foreign memory; all storage is visible in
source.

Before `Main::main` runs, the runtime installs `Main.console` and logically
zero-initializes all other `Main` fields (zero scalars/arrays, recursive zero
records, and first-case sums with zeroed payloads). Local variables start
uninitialized and exist only after their initializers finish.

Records and sum payloads initialize fields in declaration order. Constructor
arguments, call arguments, assignments, and operands evaluate once left to
right. Arrays have fixed length and never allocate. Indexed assignments evaluate
the base and index and check bounds before evaluating the right-hand side; a
bounds trap skips right-side effects.

<a id="epsilon-constructor-payload-establishment-order"></a>

Sum constructors evaluate each argument once and immediately write its payload
field before evaluating the next argument. If evaluating or writing a field
traps or exits, construction stops and later arguments never run, while earlier
effects remain visible. In particular, an out-of-range `u8` payload traps as
`ByteRange` before any later argument runs. The sum value exists only after all
fields succeed.

Array and view indexing evaluates base then index, trapping as `Bounds` outside
`0..length-1`. Slicing `array[start..end]` requires `0 <= start <= end <= length` or traps
as `Bounds`. `.len` returns `i32`.

`.as_slice` is valid only on a complete fixed-array value that has an assignable
place. It evaluates the receiver once and returns a non-place immutable `@[Element]`
view over `0..CAPACITY` with no allocation, copy, or trap. A fixed array without a
place rejects as `InvalidPlace` at the receiver's start; any other complete
receiver type (including an existing view) rejects as `TypeMismatch` at the
postfix expression's start. Unresolved receivers add no `.as_slice` error. A
record field named `as_slice` stays an ordinary field because contextual members
apply only after checking the base type.

Because postfix operators chain, `array.as_slice()` parses as
`(array.as_slice)()` and rejects as `TypeMismatch` because views are not
callable.

## 7. Scalar operations

`i32` is signed two's-complement (`-2147483648..2147483647`):

- `+`, `-`, and `*` trap as `Overflow` outside `i32` range;
- `+%` adds two `i32` operands modulo 2^32 and interprets the low word as
  signed `i32`. It is the only wrapping arithmetic operator. Like `+`, it is
  left associative and evaluates both operands in order;
- `/` truncates toward zero and `%` keeps the dividend's sign;
- dividing or taking remainder by zero traps as `DivisionByZero`;
- `-2147483648 / -1` (and remainder) traps as `SignedDivisionOverflow`;
- shifts require a count in `0..31` or trap as `ShiftCount`; `<<` wraps in 32
  bits and `>>` is arithmetic;
- `&`, `^`, and `|` operate bitwise on 32 bits;
- comparisons return `0` or `1`.

There is no implicit truthiness: `true` is `1` and `false` is `0`. `&&` and `||`
evaluate left to right, short-circuit, and trap as `NonBoolean` on any evaluated
operand other than `0` or `1`. `assert` checks the same Boolean rule and traps
as `Assertion` on `0`.

`min` and `max` are ordinary identifiers with no special meaning.

## 8. Machines, states, and transitions

Named decision: `epsilon-expression-arm-results` (2026-11-03). Transition arms
evaluate to expression results like Omega instead of using arm-level
`return expression?`. A value expression returns that value; a value-returning
machine call forwards its result; `{}` marks explicit resultless completion (not
a general block or value type); state calls keep same-invocation transfer
semantics.

```text
transition code {
  0 -> 7
  3 -> compute()
  _ -> fallback()
}
```

Here `compute` and `fallback` return the enclosing machine's return type; a
resultless machine can use `_ -> {}`. Block-level `return expression?;` is
unchanged, while `-> return` and `-> return expression` are retired. Parsing
expression arms no longer peeks ahead to distinguish nullable returns from the
next pattern.

Unqualified calls pass arguments by value. Owner-qualified data machines also
bind `@mutable self` to the receiver's mutable place. Side effects commit before
return. Recursion and state cycles are allowed with no termination annotations.

Callable resolution precedes arity and type checks: `Owner::name(...)` looks up
only sum cases, `value.name(...)` looks up only receiver machines, and bare
`name(...)` looks up only unqualified machines. Context, return type, arity, and
declaration order never switch namespaces. Constructors are never call
statements or control targets. In a transition continuation, an ambiguous
state/machine name, a bare state name, or a bare machine name all reject as
`InvalidControlTarget` at the continuation's first byte (bare states record no
state reference, while bare machines may retain callable lookup without forming
a call).

Body and control checking forms a finite dependency DAG rather than ad-hoc error
recovery. Every child expression is checked independently even if its parent
fails, and the checker can keep only the smallest-offset error online. A failed
child supplies no fake error type, guessed `i32`, place, or callable; a parent
rule fires only when all child facts it needs succeed.

Once a call head resolves and fits its context, arity checks run independently
of argument typing, so `ArityMismatch` can coexist with an error inside an
argument. Argument type checks require both arity success and complete argument
facts, and only then produce the call's result. A wrong-context target reports
`InvalidControlTarget` or `TypeMismatch` without checking arity or argument
types, though argument expressions still check on their own.

A complete expression yields a value (with type and optional place), a
resultless call, or a `never` call. Place-requiring operations accept only
complete values and report `InvalidPlace` when no place exists (unresolved
expressions do not). Using a resultless call as a value reports `TypeMismatch`—at
the argument expression's first byte (including outer `(`) when passed directly
as a machine or constructor argument. A `never` call is valid only as a
semicolon-terminated statement or a machine continuation; embedding it anywhere
else reports `InvalidTerminal` (at the call head even if grouped), and any later
executable construct in the same block reports `InvalidTerminal` at its closing
`;` or `}`. Immutable views simply carry no place.

Projections require complete base and index/bound facts. Missing members report
`UnknownName` at the member name; wrong member kinds, unsupported contextual
receivers, or non-`i32` indexes/bounds report `TypeMismatch` at the enclosing
postfix start. `.as_slice` is the one contextual member requiring a place,
reporting `InvalidPlace` on a non-place fixed array.

All other body/control errors use exact anchors: enclosing expression start for
unary/binary/call/constructor/postfix errors; application start for arity; left
side or receiver start for `InvalidPlace`; initializer, right side, asserted
expression, returned expression, or subject start for `let`, assignment,
`assert`, return, and transition type mismatches; `return` for a missing return
value; continuation start for `InvalidControlTarget`; and the misplaced `never`
call or following statement's `;`/`}` for `InvalidTerminal`.

All body/control errors merge by smallest packed offset; identical
`(offset, reason)` pairs collapse, and two distinct reasons at the same offset
are a compiler bug (`InternalFailure`), never broken by reason-code order. An
arity failure blocks any parent rule that depends on the call's result. Runtime
short-circuiting and branch selection never skip static checking of any child.

Every entry and state block has one local exit effect:

```text
Falloff | ReturnNone | ReturnValue(type) | NoNormalReturn | StateTransfer(state)
```

Resultless machines allow `Falloff`, `ReturnNone`, `NoNormalReturn`, and
`StateTransfer`. Machines returning `ResultType` allow matching `ReturnValue(ResultType)`,
`NoNormalReturn`, and `StateTransfer`. `never` machines allow only
`NoNormalReturn` and `StateTransfer`. Disallowed falloff rejects as
`TypeMismatch` at the block's closing `}`. Every block (including unreachable
states) checks locally with no reachability or termination analysis.

States are control labels within one machine invocation; arguments bind
simultaneously on transfer. A transition evaluates its subject once, matches
arms in source order, and runs only the matching continuation. State transfers
yield `StateTransfer` and fit any machine return type because every state checks
against the enclosing machine's return type. Resultless machine continuations
yield `Falloff`; `never` continuations yield `NoNormalReturn`; value-returning
machine continuations and value expressions yield `ReturnValue(type)` and must
match the machine's return type (mismatches anchor at the expression start). `{}`
yields `ReturnNone` and is valid only in resultless machines (mismatches anchor
at `{`). Nothing runs after a continuation finishes; arms never fall through.

A transition has at least one arm and at most one `_`, which must be last. Any
pattern after `_` (including another `_`) rejects as `UnexpectedToken` at that
token. Wildcards never trigger `DuplicatePattern`.

A sum transition must either name every case once or end with `_` (inclusive
`or`, so keeping a trailing `_` after listing all cases stays valid). Scalar
transitions match integers, quoted bytes, or Booleans with an optional final
`_`; an unmatched scalar traps at runtime as `NonExhaustiveTransition`.

Pattern names resolve first: unknown owners or cases report `UnknownName` at the
name. Non-sum owners, scalar patterns on sums, case patterns on scalars, or
cases from another sum report `TypeMismatch` at the pattern's first byte and
skip duplicate/arity checks.

Compatible scalar selectors and sum cases claim semantic identity before arity
checks. A repeated identity reports `DuplicatePattern` at the later pattern even
if the first occurrence fails arity; a unique case with wrong binder count
reports `ArityMismatch` at the pattern start. Only a unique, type-compatible,
arity-valid pattern supplies typed payload binders.

Scalar selector identity is the `i32` value, not its spelling: `false`, `0`, and
`00` are identical; `true`, `1`, and `001` are identical; `'/'`, `'\x2F'`, and
`47` all mean 47. Mixing them in one transition reports `DuplicatePattern` at
the second one. Negative patterns are disallowed because unary `-` is excluded
from `nonwildcard_pattern`, so `-1 ->` rejects as `UnexpectedToken` at `-`.
Out-of-range integer tokens reject before selector checking.

Sum exhaustiveness runs only when the subject and all pattern checks succeed;
missing cases report `NonexhaustiveSum` at the subject's first byte. A pattern
type, duplicate, or arity error suppresses exhaustiveness until repaired.

Scalar transitions are not Boolean contexts: matching `7` against `true` and
`false` traps as `NonExhaustiveTransition`, not `NonBoolean` (which applies only
to `&&`, `||`, and `assert`).

## 9. Closed rejection and trap identities

`EpsilonRejectReason` is this fixed enum:

```text
InvalidSourceByte       InvalidToken          InvalidCharacterLiteral
UnterminatedString      InvalidEscape         IntegerLiteralOutOfRange
UnexpectedToken         UnexpectedEnd         DuplicateName
MissingEntry            InvalidEntry          InvalidBoundary
UnknownType             RecursiveValueType    InvalidDataShape
InvalidArrayLength      UnknownName           TypeMismatch
ArityMismatch           InvalidPlace          UseBeforeInitialization
EscapingView            InvalidControlTarget  InvalidTerminal
DuplicatePattern        NonexhaustiveSum
```

Checking runs in five phases: lexical, parse, declaration collection, type
formation, and body/control checking. The checker reports the earliest offset in
the earliest failing phase. Type-formation and body/control errors stay in
separate buckets and never compete by offset. Anchors are exact:

- invalid source bytes, tokens, escapes, names, types, places, patterns, and
  control targets anchor at their first byte;
- unterminated literals anchor at their opening quote;
- unexpected EOF, missing entry, and missing entry components anchor at source
  extent;
- duplicates anchor at the later declaration;
- invalid boundary bodies anchor at the qualified machine declaration's first
  byte;
- mixed data shapes anchor at the declaration name, zero array lengths at the
  length literal, standalone `u8` or misplaced `never` at that type token, and
  forbidden views at the outermost forbidden `&`;
- body errors follow the exact anchors in section 8.

Wire reason codes are fixed explicitly and never depend on implementation enum
order:

```text
 1 InvalidSourceByte        2 InvalidToken
 3 InvalidCharacterLiteral  4 UnterminatedString
 5 InvalidEscape            6 IntegerLiteralOutOfRange
 7 UnexpectedToken          8 UnexpectedEnd
 9 DuplicateName           10 MissingEntry
11 InvalidEntry            12 InvalidBoundary
13 UnknownType             14 RecursiveValueType
15 InvalidDataShape        16 InvalidArrayLength
17 UnknownName             18 TypeMismatch
19 ArityMismatch           20 InvalidPlace
21 UseBeforeInitialization 22 EscapingView
23 InvalidControlTarget    24 InvalidTerminal
25 DuplicatePattern        26 NonexhaustiveSum
```

Zero and unlisted codes are invalid. Changing this table requires an explicit
spec and observation-format update.

`TrapKind` is:

```text
Overflow
DivisionByZero
SignedDivisionOverflow
ShiftCount
ByteRange
Bounds
NonBoolean
Assertion
NonExhaustiveTransition
```

Wire trap codes are 1 through 9 in this exact order. A trap keeps the exact
stdout bytes written before it occurred.

## 10. Resource classification

Epsilon separates three kinds of limits:

Source-visible semantic bounds cover array lengths, `D`'s fixed buffers, `i32`/
`u8` widths, default first-case sums, and explicit capacity checks in source.
Changing `[Node; CAPACITY]` creates a new `D` program, not a new language.

Execution-profile bounds cover sealed stdin size, Alpha memory and call-stack
limits, output buffer size, and optional step limits. They are documented per
evaluator build and never change Epsilon semantics.

Private implementation budgets cover parser tables, AST arenas, symbol tables,
output buffers, recursion stacks, and temporary lowering memory. Hitting any
profile or private limit produces outer
`Incomplete(resource, limit, requested, coordinate?)` before output is
published; an internal checker/evaluator contradiction yields `InternalFailure`.
Neither is an Epsilon rejection, trap, divergence, or partial success.

Interpreted Epsilon imposes no separate static limit on hypothetical dense
memory. Array lengths bound valid indexes and values without requiring dense
allocation; sparse zero defaults and immutable sharing must preserve exact value
isolation and view behavior.

An evaluator profile accounts for actual memory consumed—retained snapshots,
temporary values, and append-only allocations where storage is not freed. A
small array can still exhaust memory under repeated updates, and a huge array
need not allocate untouched elements. All counters, offsets, and accesses must
be checked before overflowing or exceeding backing memory so exhaustion triggers
outer `Incomplete` instead of unchecked access or partial output.

Resource bounds never replace independent conformance checks or lower-chain
memory safety, and private storage tricks never add new source rejections or
traps.

Epsilon v1 sets no small language caps (such as 128 declarations, 64 locals, 4
parameters, 3 case fields, or 1,024 states). Any finite implementation limit
must fail closed as `Incomplete`.

## 11. Evaluator application and observation boundary

The Delta-written evaluator implements section 1: it checks one Epsilon source
closure, then runs the accepted program on one sealed stdin sequence. Divergence
means actual nontermination, not a returned sentinel or step limit.

The physical request/observation envelope must bind the exact evaluator binary,
source closure, stdin, resource profile, and full `RunEpsilon` result without
host parsing or policy. A private `Unsupported` result is allowed only during
development and never in a shipped entry.

Epsilon has no Alpha backend: the evaluator has no Alpha instructions, fixup
pass, tape serializer, or tape buffer. Programs simply write bytes through
`Console`; `D` emits Alpha tapes only because `alpha_bootstrap` is an Omega
target implemented inside `D`.

Evaluator correctness requires:

```text
accepted Epsilon source + sealed stdin + evaluator execution
  -> the evaluator observation equals RunEpsilon(source, stdin)
```

Independent checks derive Epsilon behavior directly from this spec. The
evaluator may use private runtime structures, but may not shell out to an
Epsilon compiler, Alpha assembler, host compiler, or another semantic stage.
Agreement with another implementation is a useful cross-check, not a substitute
for spec-based verification.

## 12. Conformance and change control

A conforming implementation supplies:

1. positive and negative tests for this grammar and every rejection reason;
2. exact byte-offset, trap, evaluation-order, and I/O tests;
3. whole-closure forward-reference and fixed-storage tests;
4. resource-limit tests proving exhaustion emits no Epsilon observation;
5. independent refinement tests mutating source, stdin, profile, and output.

No legacy Epsilon corpus defines the language: the old translator and samples
were deleted and carry no backward-compatibility weight. New syntax or semantics
require an explicit spec update justified by `D`'s concrete needs and total
audit cost.
