# Invocation contracts and live facts

These rules define source-language obligations, not a list of patterns
recognized by the Rust compiler.
[Mathematical proof contracts](../proofs/contracts.md) define theorem meaning,
assumptions, bundles, and evidence;
[Terminal fact validity](../terminal-psi/fact_validity.md) governs which
premises emitted obligations may use.

## Requirement clauses

Named decision: `requires-clause-unification`, settled 2026-10-28.

`where` is retired from Omega syntax. `requires` introduces predicates on data
declarations, named domains, generic declarations, and machines, as well as
structural or nominal static-callable requirements. Assembly blocks place their
contract clauses directly after `asm` with no grouping keyword. There is no
compatibility spelling or second proof system for `where`.

Each declaration sets the subject, scope, and checking boundary:

| Context | Requirement |
| --- | --- |
| Data declaration | Default-domain validity obligations on the complete value; construction, consumption, and invariant windows keep their ordinary rules. |
| Named domain | Membership obligations on the exact qualified subject, without changing establishment or access routes. |
| Generic declaration | Obligations on the admitted argument tuple, including static type equations and complete callable contracts. |
| Machine | Entry obligations proved at every invocation under exact actual-argument substitution. |
| Inline assembly or local assembly machine | Incoming-edge assertions over the exact modeled machine state. Callable assembly machines keep the ordinary machine contract. |

Data and domain predicates keep their logical `self` subject without adding a
machine receiver, implicit argument, borrow, or authority. Generic constraints
keep binder kinds, static/runtime boundaries, type-equation inference, and
specialization rules; an entry predicate never makes a runtime value static.
Repeated predicate clauses in one scope conjoin. `ensures` remains the separate
normal-completion guarantee and proof obligation. For carrier-generic domains,
[integer-family eligibility](generics.md#integer-carrier-constraints) constrains
the generic type application and checks before the subject predicate — a
difference of checking scope, not a special first `requires` clause or license
for a predicate to justify its own formation.

A static callable parameter states its contract through its type:
`const Step: ReadStep` names a structural callable alias, while
`const Handler: Trait::requirement` is nominal under
[typed static parameters](generics.md#typed-static-parameters). Both are
originating contracts. `const Step: machine` may instead
[infer its exact type](generics.md#inferred-callable-parameter-types); neither
form guesses a contract from a call site's shape.

Assembly drops the grouping keyword rather than replacing it with `requires`:
`asm requires ready ...` states one entry requirement, and
`asm clobbers none { ... }` needs no predicate clause. Body-level `requires`,
`ensures`, and `clobbers` keep their checking boundaries. Nested `asm machine`
blocks carry entry and exit assertions under
[checked assembly](assembly.md#contracts-and-clobbers), while an enclosing
callable machine's postcondition still holds at normal completion. No assertion
becomes an admission or overrides the instruction catalog.

## Machine header delimiters

Named decision: `machine-clause-delimiters`, confirmed 2026-10-30.

Machine header clauses never take trailing semicolons. This applies to
`requires`, `ensures`, `reaches`, `invokes`, `suspends` / `suspends?`,
`blocks` / `blocks?`, `crashes` / `crashes?`, `terminates?`, `terminates by`,
and all other header clauses. The next clause keyword or the body ends a
clause, and newlines do not change ownership. A checked machine moves directly
from its last clause to its body; a semicolon before the body cannot terminate
a clause and continue the same declaration.

A bodyless machine declaration or requirement ends with one semicolon after its
complete header. That semicolon terminates the declaration, not whichever
clause comes last.

A structural callable parameter names a type alias. Clauses inside the alias
belong to the callable; clauses on the machine using it belong to that machine.

```omega
data ReadStep = machine() -> u64;

machine invoke<const Step: ReadStep>() -> u64
crashes? Trap
{
    Step()
}
```

Here `ReadStep` gets the default termination guarantee, and `crashes? Trap`
belongs to `invoke`. Put a crash ceiling on `Step` inside the alias instead.
One alias can list multiple operational clauses:

```omega
data WaitForValue = machine() -> u64
    suspends?
    blocks?
    terminates?;
```

A [theorem's proof contract](../proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use)
uses the same rule: the alias's final semicolon closes its signature, and the
theorem names that alias in its generic header so later premises and
conclusions belong to the theorem. Nested proof contracts each have their own
alias and terminator. Statements, data fields, and other declarations keep
their usual punctuation.

## Bindings and arrivals

A machine enters its own executable body directly — there is no separate entry
member, and trailing nested declarations scope helper names rather than runtime
data ([nested machines](machines.md#nested-machines-and-identity) defines
visibility, declaration order, and flattening). Ordinary and terminal calls
both pass explicit parameters. Context records and their borrows are passed
like any other argument; nothing implicitly captures or rebinds a receiver or
enclosing activation.

A runtime parameter or local cannot shadow a visible value parameter, local, or
`const` generic value binder. The compiler checks resolved identifiers at every
`let` and [pattern binding](patterns.md#bare-names-in-dispatch-arms), including
duplicates within one pattern. Last use keeps the name in scope, while disjoint
arms or blocks may reuse names. Types and package or imported constants may
share spellings.

An ordinary terminal value or permitted implicit Unit completion ends the
invocation and must satisfy its declared result and return contract.

A transition explicitly passes the target machine's arguments. Executable
expressions name the current invocation's parameters or earlier locals, while
arrival contracts name the target's parameters; matching spellings never
recover enclosing or sibling runtime bindings. Nominal member and case
selection keep their declared owner, including payload projections rooted at an
explicit context argument.

A machine's `requires` holds at every invocation, including terminal and
recursive calls: each arrival proves the target's requirements and declared
domains under actual-argument substitution. Nesting never re-assumes the
parent's entry requirements, imports its return guarantees, or restores facts
invalidated by mutation. Live caller facts can discharge a nested helper's
requirements; inferred requirements are allowed only under
[private entry inference](#private-entry-inference) and must hold at every
arrival rather than coming from lexical ancestry. Every invocation checks both
sides of its contract. A recursive contract never proves itself; induction
requires the well-founded obligations in [termination](termination.md).

Arrival substitution is simultaneous and identity-based. Scalar arguments keep
their evaluation snapshots, and facts about referenced storage must survive
writes from later arguments. A same-named formal never aliases an unrelated
caller value. Every reachable predecessor enters a join — unknown inputs cannot
be dropped to keep a convenient invariant. Joins intersect facts, and
predecessors supplying one value must agree on its exact declared domain set
under [literals and expected types](domains.md#literals-and-expected-types). A
minimum collection length is not an exact extent, and declaration initializers
are not recurring loop invariants.

## Contract inputs and working values

Named decision: `mutable-parameter-contract-name`, settled 2026-11-13.

Contract parameter names refer to immutable logical inputs, while executable
parameter bindings hold local working values initialized from those inputs. In
`requires`, `ensures`, and declared crash-route guards, a by-value parameter
name always means the supplied input, never the value later stored in its
working binding. Marking a parameter `mutable`, reassigning it, or lending its
storage to a mutating helper never rebinds the contract input, while executable
code and guards inside the body observe the current working value.

For example, `result == position + step` relates the result to the supplied
`position` and `step` even if the body increments a mutable `position`
parameter: inputs 3 and 2 returning 5 satisfy it, just as if the body used a
separate mutable local. Writing `old(position)` in that postcondition is also
allowed for the by-value scalar and names the same input with no extra
snapshot.

A reference input captures the supplied referent's identity, not a deep
snapshot of reachable storage. In a postcondition, reading through that
reference observes the referent at normal completion, while `old(...)` observes
its entry state under ordinary validity and observation rules. The same rule
applies to references stored inside owned input records: inline owned fields
refer to the original input value, while reads through contained references
depend on the observed storage revision. Capturing a reference never freezes
its target's contents.

Logical input subjects need no runtime copy and duplicate no ownership, loan,
access, or issuance authority. Consuming an input preserves facts about its
original value, but those facts cannot revive the value or authorize an invalid
read or authority use. Ordinary fact dependencies, loan lifetimes, and total
contract-formation rules still apply.

Every ordinary, recursive, nested, and terminal call establishes fresh logical
inputs from its own evaluated arguments for both call substitution and body
checking. A terminal call's result must satisfy the enclosing invocation's
postcondition against the enclosing original inputs; the callee's new inputs
never replace them.

## Local call summaries

Named decision: `callee-result-body-summary`, settled 2026-11-11.
An exact checked call within the same fingerprinted verification unit may use
both the callee's written contract and checked body-derived result and state
facts. A written `ensures` sets a minimum guarantee without discarding stronger
local facts: if both normal-return branches of a local machine yield `false`,
its local summary establishes `result == false` even without an authored
postcondition.

Contracts cannot form cycles. If a machine's `requires` or `ensures` calls a
machine whose contract — directly or indirectly — calls back into the first,
the compiler rejects the program even when every body is non-recursive. State
the fact directly instead, such as `ensures result == value`.

Across a verification-unit boundary, calls rely strictly on the published
contract; extra semantic result or state guarantees needed by outside callers
must be written explicitly rather than exported from the body. Published
contracts still include inferred reach, write frames, ownership, borrow
origins, validity, and callback dependencies — this rule does not reduce them
to authored header text. Absence of normal return is not exported implicitly; it
crosses the boundary only through the result type or postcondition under
[published no-return](#published-no-return). Compile-time evaluation and
mathematical definitions keep their existing admission and computation rules.

An abstract requirement, unknown callable, or replaceable boundary uses only
its interface contract even when a candidate implementation lives in the same
unit; generic bodies must check for every admitted selection. Stronger facts
about a retained exact callable selection require checked evidence inside the
same unit — predicted targets, specialization against current implementations,
and optimizer inlining grant no source proof premises. Authored
[callback-result forwarding](effects.md#callback-result-relations) exposes
relationships across the interface without opening the implementation body.

### Verification-unit boundary

Unit membership is a deterministic checking input, fixed before proof checking
and recorded with its fingerprint in the checked artifact. The checker reports
the grouping it used and which call edges cross it. Importing available source,
sharing a compiler process, changing optimization, or inlining must never
silently widen a unit. Moving a helper across a boundary may require an
authored contract; optimization can never make an unprovable source program
valid.

Relying on a body-derived fact records a dependency on that exact checked body
and the summaries it uses, invalidating dependent local proofs when those
change. A client relying only on a published postcondition acquires no
dependency on an unrelated local result constant. Separately published
operational summaries keep their own dependency rules.

Summaries describe formal parameters, entry-state storage, outcomes, and
results with exact place paths, versions, and alias/custody conditions. The
checker derives and verifies a reusable summary against the body, and each call
substitutes its actual arguments and proves the entry conditions; call-specific
facts never become unconditional callee guarantees. Every relevant path and
normal return contributes, and recursive groups need checked invariants or
induction rather than assuming a proposed summary around a cycle.

## Private entry inference

Named decision: `nested-helper-caller-facts`, settled 2026-11-11.
A private checked helper that omits `requires` may infer routine safety
preconditions — for example, a helper computing `n - 1` on `u32` can infer
`n > 0` in its local summary. Every ordinary, terminal, and recursive arrival
must prove that inferred condition under actual-argument substitution. Passing
the helper as a callable checks its effective requirement against the receiving
contract; no conversion can hide a narrower accepted domain.

Any authored `requires` clause is complete, even on a private helper: inference
never conjoins extra entry conditions to make the body pass. Under
`requires n <= 7`, subtracting 1 must handle zero or reject until the author
adds the positive bound. `requires true` demands every otherwise valid input.
Declared parameter types, domains, and other entry obligations still apply.

Public machines and implementations checked against a declared requirement must
accept every input their published or originating contract admits; omitting a
clause never allows inferred narrowing there, even when local output facts are
stronger. Every authored `ensures` remains an independent proof obligation on
the body regardless of what inference observes.

### Required local inference

Routine local inference tracks constants, copied-value relations, simple
arithmetic relations and bounds, branch and case facts, and facts preserved
across provably disjoint writes. Exact local helper calls carry these facts
through checked summaries so extracting a helper does not lose them. The
[delivery cases](../../drafts/designs/local_inference_and_contracts.md#acceptance)
pin the required baseline; this is not general discovery of arbitrary
contracts, recursive invariants, or termination measures.

Where local inference cannot supply a fact, write a contract or proof. Existing
proof-work and `Incomplete` rules handle bounded or unsupported cases. The
checker never assumes missing facts, inserts runtime guards, or invents
domains, permissions, ownership authority, or arithmetic policies.

## Unreachable branches

Named decision: `scoped-contradiction-elimination`, settled 2026-11-03.

A checked contradiction among valid premises proves an arrival impossible and
closes obligations on that path by constructive
[contradiction elimination](../proofs/classicality.md#contradiction-elimination).
The contradiction must track exact subjects, storage versions, scope, and
premise dependencies. Failing to prove an obligation never proves an arrival
impossible, and a dead branch never feeds facts back to a reachable
predecessor. Syntax, typing, and operand well-formedness still apply.

By default, the compiler emits an unreachable-branch warning when an authored
branch contradicts its machine's entry contract or established source facts
independently of specialization, naming the branch condition and conflicting
premises with their source locations where available. It does not warn solely
because generic specialization or compile-time selection eliminates a branch,
though a generic branch that already contradicts its own contract still warns.
Proof-internal impossible cases do not each trigger source warnings.

This warning is advisory, not a language error. Proving unreachability, pruning
code, and emitting a warning are separate steps, and proof soundness depends on
neither pruning nor warnings.

## Statements after a call that never returns

Named decision: `code-after-no-return-call`, settled 2026-11-13.

When checked call evidence excludes normal return, the call has no normal
successor. Executable statements following it on that path are unreachable, not
errors: the compiler accepts the program and those statements never execute.

```omega
machine shutdown(code: i32)
reaches ProcessExit
{
    ProcessExit::exit_process(code);

    let unused: u32 = 7; // Warning: unreachable after a non-returning call.
}
```

This applies the [unreachable-branch](#unreachable-branches) rule to a
statement sequence rather than adding a second rule:

| Situation | Result |
| --- | --- |
| Checked evidence establishes that the call cannot return normally | The following executable statements are accepted as unreachable, with a warning by default. |
| The call can return on some paths | The continuation is checked on those returning paths. |
| Non-return is unknown | The continuation is not assumed unreachable. |
| Unreachability arises only through generic specialization or compile-time selection | Accepted; no warning solely for that specialization. |
| Nested machine declarations follow the call | They are declarations, not statements after the call, and are checked normally. |

Evidence comes strictly from the call's checked outcome under normal contract
and summary-visibility rules — never from a callee's name, a reach ceiling, or
an optimizer prediction. `reaches ProcessExit` means the callee may exit, not
that it always does
([process exit](process_exit.md#progress-and-conditional-calls)).

Unreachable statements remain source code: the compiler still checks syntax,
name resolution, types, and declarations, rejecting unknown machines or
malformed types anywhere they appear. Obligations that would require reaching
the dead continuation demand no fresh proofs, resources, or ownership
dispositions. The reachable prefix — including argument evaluation and the
call's own authority and requirement checks — is checked in full.

The compiler invents no normal return. Unreachable statements produce no
continuation, synthetic Unit result, post-call cleanup edge, ownership
frontier, or `ensures` fact for a surviving path. Calls ending in process exit
keep their [abandonment](process_exit.md#abandonment-and-survivors) semantics.

The compiler emits one advisory warning at the first unreachable statement with
a note pointing to the non-returning call, rather than warning on every
subsequent statement. As with unreachable branches, the warning is not an
error, and soundness relies on neither warnings nor pruning. No keyword or
completion construct is added; core
[`Never`](data_and_literals.md#the-uninhabited-type-never) is an ordinary data
declaration.

### Published no-return

Named decision: `published-no-return`, ratified 2026-11-13.

Callers in another verification unit learn that a call never returns normally
only from its published contract, in one of two ways:

| Published form | Meaning |
| --- | --- |
| `-> Never`, or another result type proved uninhabited | No normal return can occur. The call is also accepted where a value of any type is expected. |
| A normal-return postcondition that is impossible after substituting the actual arguments, such as `ensures false`, or `ensures !fatal` called with `fatal == true` | No normal return can occur for that call. Its declared type is unchanged: value uses that already type-check remain valid, and it gains no uninhabited-type compatibility. |

Both trigger the no-normal-successor rule above. Inside one verification unit,
a checked body-derived outcome can also prove non-return under
[local call summaries](#local-call-summaries). Across a boundary — or through
an abstract requirement, unknown callable, or replaceable boundary — only the
visible contract counts: stronger implementations never strengthen it, and
private bodies are never inspected. An implementation inherits its
requirement's no-return guarantee and cannot drop it. A checked body with an
uninhabited return type or impossible postcondition rejects any reachable
normal return at its declaration rather than at callers. Opaque or foreign
implementations must justify the promise through admission.

Non-return grants no termination, crash permission, process-exit authority, or
resource disposition; those stay with `terminates?`, `crashes` / `crashes?`,
`reaches`, and the terminal operation's contract. A machine that exits or
crashes on some paths and returns on others keeps its normal return type, and
its `ensures` applies to the returning paths.

```omega
public machine quit(code: i32) -> Never
reaches ProcessExit
{
    ProcessExit::exit_process(code);
}

public machine checked_value(value: u32, fatal: bool) -> u32
reaches ProcessExit
ensures result == value
{
    transition fatal {
        true -> ProcessExit::exit_process(1),
        false -> value,
    }
}
```

`quit` publishes that it never returns. `checked_value` returns a `u32` meeting
its postcondition whenever it returns, and the exit arm type-checks as `u32`
because `exit_process` returns `Never`.

Two advisory diagnostics apply: a public checked body with no reachable normal
return whose signature permits return may suggest `-> Never` (leaving the
author free to keep return possible), and a caller that fails to prove code
after a call is told that the callee's published contract permits normal return
without inspecting the callee's body.

## Terminal calls in transition arms

Every transition target resolves as a machine, nested or top-level. A terminal
call is one whose normal result completes the current machine, including Unit
completion. Argument checks, result types, postconditions, cleanup, crashes,
and no-return behavior follow ordinary call-and-completion rules. Only the
selected arm executes, evaluating operands once.

Terminal calls take the same operational acknowledgements as ordinary calls:

```omega
// Assuming Storage::read permits both suspension and blocking:
transition {
    _ -> suspends? blocks? Storage::read(storage),
}
```

This runs `Storage::read` in the current activation and forwards its normal
result without spawning or detaching a task. If the call parks, the enclosing
machine stays pending: neither syntactic tail position nor suspension triggers
early return, cleanup, or storage reclamation. Cleanup-bearing completion edges
still discharge their obligations. Tail-call lowering may eliminate unnecessary
control state only while preserving all live backing, loans, custody, and
completion obligations, and recursive runtime calls still obey the
no-accumulated-frames rule.

A terminal call never extends a loan. A caller-local loan passed into a
terminal call closes after the last use of that loan and every loan derived
from it — even when that last use happens inside the callee's terminal chain —
as [borrows and aliases](ownership.md#borrows-and-aliases) requires for all
loans. Once closed, subsequent reads and writes check only against loans still
live at that point.

Nested machine calls get no marker exemption: their checked call envelope sets
the required `suspends`/`suspends?` and `blocks`/`blocks?` acknowledgements,
including in terminal position, even if lowering compiles the call to a jump.
Markers never change name resolution. Missing or partial acknowledgements
reject; conservative `?` markers stay allowed under
[effects](effects.md#call-site-acknowledgements). The same
[loan preservation rules](../resources/suspension.md#borrows-across-suspension)
apply to suspending terminal calls as to any other suspending call.

## Mutation and subject identity

Facts bind to exact subjects and program points. An assignment first
[captures its destination place](expressions.md#evaluation-schedule) —
including its selectors and bounds at that point — then evaluates the
right-hand side and its effects, captures transferable evidence, invalidates
overlapping destination facts, and installs the new value at the captured
place. Mutations on the right-hand side invalidate their overlapping facts as
they happen; capturing a selector does not imply its live binding still holds
its earlier value. Uninitialized storage has no assumed zero, and copies carry
facts about the captured value rather than expressions re-evaluated after
mutation.

A reference names live storage, not its earlier contents. Reassigning a local
reference binding updates that binding without redirecting aliases taken from
its old value, while writing through the reference updates its referent rather
than the binding. Stored reference leaves keep their captured origins until
replacement or exposure invalidates them. Matching types or lifetimes never
prove a returned reference's storage origin.

Caller-visible mutation summaries cover both operand evaluation and callee
writes. A complete empty summary preserves facts; an unknown summary proves no
non-interference. Fact invalidation uses storage footprints, whereas borrow
checking uses access routes. Neither may-write summaries nor origin recovery
grant loans, allow moves, or discharge linear claims.

### Restoring a saved scalar value

Named decision: `restored-scalar-value-facts`, ratified 2026-11-02.

Reading an integer from a valid ordinary place captures its value. Overwriting
that place invalidates facts about the storage, not about the saved copy.
Writing the saved value back creates a new equality between the place's current
contents and that saved value, so a later guard on any copy of that saved
version can justify a requirement on the restored contents. This is fresh
evidence from the restoring write, not resurrection of invalidated storage
facts.

The checker must prove the captured place, index identity, saved value, and
absence of intervening invalidating effects at the use. A different saved
value, changed selector, possible aliasing write, or unknown call effect
supplies no equality. Entry storage can supply an initialized reaching value
without an earlier write in the body, while uninitialized storage has no
inferred zero or initialization.
[Terminal fact rules](../terminal-psi/fact_validity.md#restored-scalar-values)
carry the same distinction into lowered proofs.

Analysis may bound its value and storage tracking and conservatively drop a
relation, requiring fresh evidence afterward. This decision neither demands an
unbounded write history nor allows discarding a proved relation solely because
an earlier write preceded the restoration.

## Returns and proof use

Normal returns must prove postconditions for both value and Unit results. An
implicit return occurs after the last executable statement, never after
trailing declarations. A returning arm uses its own live facts. A terminal call
must satisfy both the callee's result and the caller's completion contract;
lexical nesting adds no extra return targets. Crash edges are not normal
returns. Synthetic `result` names the exact returned value, and
output-reference parameters keep their actual reference origins.

Exit proofs consume live facts, never the conclusion being proved. Carrying a
reference subject across a call or loop edge never carries an expired entry
assumption, and declaration scopes cannot borrow a sibling invocation's facts.
Outcome-specific guarantees follow the matching nominal result case separately
from unconditional guarantees, under
[proof availability](../proofs/contracts.md#identity-availability-and-erasure).

Under [contract-based repair](dependent_values.md#contract-based-repair), a
successor's checked `ensures` can prove the enclosing machine's completion
promise on the exact borrowed subject once its `requires` and parameter/default
domains hold at entry; those postconditions become usable only on the matching
completed outcome. The lender's qualification and restoration duty stay tied to
the original storage across intermediate transfers — neither weakening the
displayed view nor composing a future guarantee makes the qualification true
mid-repair. Well-founded recursion rules govern cyclic compositions; a promise
never proves itself.

Using a call as a total predicate term requires termination and no crash
routes; equality conditional on normal return does not prove totality. Repeated
calls require effect- and observation-free semantics with identical targets and
inputs; an empty write summary alone does not prove repeatability.

Source proof search may be incomplete: failing to infer an invariant, normalize
a term, or prove a supported implication yields no fact and is not a
refutation. [Required automatic discharge](../proofs/contracts.md#required-automatic-discharge)
lists the obligations every checker must prove unaided.
