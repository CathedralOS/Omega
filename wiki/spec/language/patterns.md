# Patterns and dispatch

A dispatch evaluates its subject once, tests arms in source order, and runs
only the first matching arm. Matching adds facts valid for that subject and
program point; skipped arms do not run. Both forms share the same pattern
vocabulary. They differ in where normal execution continues.

In both forms, a comma separates each arm from the next, including after a
block-valued `match` arm. The final arm may end with a trailing comma.
A newline alone never separates arms.

Decomposing a `some` package opens its witness once for that stable subject and
storage version across all dependent fields. Patterns cannot guess the concrete
witness, equate it with another package's witness, or let dependent bindings
escape their valid scope. This follows the ordinary
[package opening rules](some_packages.md#opening-by-stable-subject), not a
runtime type test.

## Local work and terminal dispatch

`match` is local. Every normally completing arm rejoins the surrounding
expression or statement with a compatible value (possibly Unit). Arms may
bind locals, assign, call machines and nest matches. An arm's final expression
yields to the match, never directly to the machine. A match cannot be the
machine's terminal expression, even through parentheses or a block tail.
No `transition` may occur inside a match. A crash or a call that never
returns has no normal continuation; it does not supply an early result.

`transition` is the final executable statement of a machine, not an
expression. Each arm selects exactly one exit:

- Complete with a value, including a constructed aggregate, or with Unit (`{}`).
- Make one [terminal call](state_contracts.md#terminal-calls-in-transition-arms)
  and forward its result unchanged.
- Crash directly (for example, `{ crash Abort; }`). This and `{}` are
  terminal forms, not general statement blocks.

Transition subjects, guards (including subjectless tests), result expressions
and successor arguments may use ordinary value operations such as projections,
comparisons, arithmetic and casts. None may contain a statement block,
`match`, another `transition` or an intermediate call, at any depth. The
only call allowed occupies the entire arm after the arrow, including any required
acknowledgements. This also excludes calls in its callee expression and
calls hidden in indices or aggregate fields. Resolving an operator to a
user machine does not exempt that intermediate call. Check before folding
or inlining; purity does not grant an exception.

```omega
let ready: bool8 = check(input);
transition ready && remaining > 0 {
    false -> 0,
    true -> process(input, remaining - 1),
}
```

Here the true arm knows `remaining > 0` for the subtraction. Neither
`transition check(input) { ... }` nor `true -> process(input, size(input))`
is valid. Compute shared inputs before dispatch. If only one path should
perform the work, put it in that successor machine, not before the test.

## Pattern subjects and bindings

Scalars match value patterns; records match structural or domain patterns;
sums match case patterns, domain patterns, and payload bindings. Tuple dispatch
combines component patterns, and `_` ignores a component without binding a
value or establishing facts about it. Payload bindings require a known case
shape.

```omega
transition header {
    Header { ok: 0, version } -> accept(version),
    Header { ok as _, version as _ } -> reject(),
}
```

In a record pattern, `field` binds the field, `field as name` binds it under a
new name, `field as _` ignores it, and `field: value` tests ordinary projected
equality. Without `..`, a structural pattern must list every field so adding a
field breaks incomplete patterns; `..` opts out of that check in arm position.
Extraction reads the saved subject and obeys ordinary ownership and borrow
rules.

## Data and case decomposition

Records decompose into their declared fields, and sums match by case. When a
record [holds a sum](data_and_literals.md#records-sums-and-nested-declarations),
it decomposes into its fields and code matches the sum field like any other
subject:

```omega
data Command {
    command_id: u64;

    operation: data Operation {
        case GetUser(user_id: u64);
        case CountUsers;
    };
}

machine targets_one_user(operation: @Command::Operation) -> bool8 {
    transition operation {
        Command::Operation::GetUser { user_id as _ } -> true,
        Command::Operation::CountUsers -> false,
    }
}

machine inspect(command: @Command) -> bool8 {
    targets_one_user(@command.operation)
}
```

Named and positional patterns express the same record decomposition. Positional
patterns bind fields by semantic declaration order — not stable schema numbers,
physical offsets, or layout order — and binding names need not match field
names. For `Command`, the positional pattern is `(_, operation)`. Named
patterns mention each field once, and positional patterns match the exact field
count unless an explicit `..` waives the rest. Ignoring a field with `_` or
`field as _` omits only the binding, never ownership, cleanup, or validity
obligations.

A case pattern destructures only that case's payload, and case names keep their
owner-qualified paths. Patterns are one level deep: a record pattern binds or
tests its own fields and cannot embed a case pattern. Match a held sum as its
own subject, alone or inside a tuple:

```omega
transition command.operation {
    Command::Operation::GetUser { user_id } -> lookup(user_id),
    Command::Operation::CountUsers -> count(),
}
```

To test the command ID as well, use a tuple instead:

```omega
transition (command.command_id, command.operation) {
    (0, _) -> reject(),
    (_, Command::Operation::GetUser { user_id }) -> lookup(user_id),
    (_, Command::Operation::CountUsers) -> count(),
}
```

Tuple dispatch preserves ordinary ownership and borrowing for each component:
inspecting a non-copy field does not move it out of a borrowed parent. The
parent's live predicates combine with the case fact on `command.operation` just as in
a direct match.

Patterns have no `case` selector and records have no case-only component.

### A sum held in a field

A field holding a sum is an ordinary projected place, governed by the standard
fact, loan, and invariant rules without special cases.

- **The case fact belongs to the place.** Matching or testing `command.operation`
  establishes a fact about that exact field place. Outer bindings and valid
  facts stay live inside nested matches, and mutations invalidate facts under
  ordinary footprint rules.
- **The holder's predicates combine with it.** Matching `command.operation` on an
  established `Command` combines the selected case with `Command`'s default-
  and named-domain predicates, including case-dependent type equalities. It
  drops no constraint on sibling fields and creates no validity or authority
  evidence.
- **A helper sees the sum's own contract.** The compiler checks a machine
  taking `@Command::Operation` independently, using the sum's default domain
  and each payload field's declared type for the matched case. Caller facts
  about the enclosing record or sibling fields do not cross the call; a helper
  that needs one declares it, and the caller proves it.
- **Lending the field keeps the holder's obligations.** Through
  `@mutable command.operation`, a helper can mutate the active payload or replace the
  case. At handback, the lender must re-establish the enclosing record's
  predicates under
  [contract-based repair](dependent_values.md#contract-based-repair).
- **Ownership is ordinary.** Borrowed decomposition preserves the subject's
  lifetime, access, and loans while leaving sibling fields as disjoint places.
  Owned decomposition follows standard move, affine cleanup, and linear-custody
  rules, and moving a sum out of its field yields an ordinary owned value.

Matching an established value combines its
[default-domain predicates](data_and_literals.md#case-constraints) and live
named-domain predicates with the matched case fact, substituted onto the exact
subject and payload bindings. Case-conditional facts come from that combination,
not from case-local clauses or a special GADT proof rule. Type equalities use
ordinary generic equality reasoning: they can justify operations and results in
the arm without a cast, without altering the selected type arguments. At joins,
only facts proved on every surviving predecessor remain. Payload mutation and
case replacement follow ordinary subject invalidation and loan rules. Each
dispatch evaluates its subject once and proves its own coverage.

## Irrefutable data bindings

Inside a machine body, `let Pattern = expression;` uses the same named or
positional record patterns as dispatch. The subject's checked type and live
facts must prove the pattern irrefutable so every admitted value matches. The
compiler rejects any pattern that can fail; a binding never inserts a hidden
branch, trap, fallback, or runtime check. Use match arms when multiple
alternatives remain possible.

For an existing `command: @Command`, the dispatch above can be written:

```omega
let Command { command_id as _, operation as action } = command;

transition action {
    Command::Operation::GetUser { user_id as _ } -> true,
    Command::Operation::CountUsers -> false,
}
```

The positional form is `let (_, operation) = command;`. Named selectors,
positional names, exact field counts, explicit rest, and ignore forms mean the
same thing as in a match pattern. The binding evaluates its initializer once and
captures its exact subject snapshot; field projections never re-evaluate it.
Bound names enter the following lexical scope only after formation,
irrefutability, access, and custody checks pass. They keep the same static
arguments, domain facts, and mutation-invalidation rules as dispatch bindings.

Owned decomposition follows ordinary move, copy, and residual-cleanup rules
without implicit cloning or weakened multiplicity. A complete consuming pattern
on a subject with consumer restrictions or a selected automatic cleanup ends
the wrapper without running automatic cleanup, and is legal only inside an
exact consumer authorized by the subject's effective `AccessPlan` under
[consumers and cleanup](ownership.md#consumers-and-cleanup). Binding a field
by value from borrowed storage requires ordinary copy eligibility; non-copy
fields need an authorized explicit borrow or waiver, never an implicit move.
Binding a borrowed field preserves the source borrow and backing lifetime
instead of copying its carrier. Destructuring introduces no reference-pattern
syntax, new binding mode, or extra access authority. Ignored components keep
their drop, retirement, and restoration obligations.

An irrefutable single-arm `match` or `transition` is also valid, though a local
binding is clearer when only decomposition is needed.

## Coverage and domain tests

Every dispatch must cover all admitted values of its subject. Missing coverage
is a compile error, never an implicit trap or fallthrough. A wildcard closes
coverage. The compiler checks each dispatch on its own: a later dispatch,
ordinary result, or explicit crash cannot cover arms omitted from an earlier
dispatch, even if lowering places their control edges adjacent.

Finite case coverage handles ordinary and historical-lineage sums, pure
case-union domains, and earlier facts that rule out impossible cases. Boolean
coverage handles `true`/`false`, complete Boolean tuple combinations, and
complementary equality/inequality guards over the same unchanged subjects.
Other value ladders, comparison chains, and predicate-domain guards need a
wildcard unless another specified rule proves coverage.

Default- or named-domain constraints exclude a case when selecting it
contradicts the subject's established facts, including exact type equalities.
Coverage uses that evidence directly rather than running unrestricted theorem
search over case predicates. If impossibility is not proved, the case still
needs an arm or an explicit proof discharging the dead arm. Failing to
construct or prove a case does not prove it impossible. A case whose payload
type is proved
[uninhabited](data_and_literals.md#the-uninhabited-type-never), such as
`Never`, needs no arm.

Write an intentional Unit completion explicitly, such as `_ -> {}`. A
value-producing context still requires a compatible result. A wildcard does not
supply missing guarantees, discharge linear ownership, or prove migration
completeness just by catching unknown input.

Executable domain tests require pure, finite runtime-checkable predicates and
any routed provenance required by
[domain membership](domains.md#refinement-and-executable-membership). A
proof-visible proposition alone does not make a test executable. Overlapping
domain arms match in first-match order; unordered union proofs do not.

## Bare names in dispatch arms

In a `match` or `transition` with a subject, a bare name binds the subject or
positional component for that arm. In `match received { count -> count }`, the
arm binds every received value. If `count` already names a visible parameter,
local, or `const count: u32` generic parameter, the compiler rejects the
binding as a [declaration error](state_contracts.md#bindings-and-arrivals). To
compare against an existing value, write the equality explicitly, as in
`received == count`.

A package or imported constant named `count` still allows a bare binding; test
the constant by value with its qualified path, such as `|limits|::count -> 1`.
The literals `true` and `false` test their Boolean values. In a dispatch
without a subject, an arm condition such as `ready -> 1` reads the existing
value of `ready`.
