# Mathematical foundation

## Decision and scope

Omega uses one dependent mathematical core with universe-polymorphic types,
proof-relevant identity, and a separate definitionally irrelevant logical layer.
Authors write both general mathematics and independently checkable program
proofs in one declaration language.

The rule reference is Gilbert, Cockx, Sozeau, and Tabareau,
[Definitional Proof-Irrelevance without K (POPL 2019)](https://doi.org/10.1145/3290316),
specifically its
[published text](https://jesper.sikanda.be/files/definitional-proof-irrelevance-without-K.pdf)—not
whatever behavior a particular proof assistant exposes. The starting core is the
predicative sMLTT calculus in sections 3.1–3.6: stratified relevant and strict
universes, dependent functions and pairs, strict empty propositions, squash, and
boxing. Section 4 covers the metatheory, and section 5's derived elimination
criterion does not allow unrestricted singleton elimination. This core excludes
the optional UIP extension (section 4.4), the impredicative variant, and
implementation-specific extensions.

The [inductive profile](inductive_profile.md) adds typed function eta, relevant
identity, the two-element type, and unified native inductive declarations.
[Set quotients](quotients.md#set-quotient-foundation) enter through an explicit
assumption-bearing interface with no new kernel reduction rules. These choices
are settled, but claiming a complete verified profile still requires their
combined metatheory, checked encodings, and implementation, which the reference
paper does not provide. [Typed function eta](inductive_profile.md#typed-function-eta)
is an explicit conversion extension, not function extensionality.

## Separate judgments

Each judgment answers a separate question; succeeding at one never stands in for
another.

| Judgment | What it establishes | What it does not establish |
| --- | --- | --- |
| Mathematical formation and checking | A term has its stated type under an exact context and calculus. | That it computes executable bits, or that its assumptions are consistent. |
| Definitional conversion | Two well-typed expressions agree under the fixed computation rules. | Arbitrary theorem-proved equality, provider agreement, or identical provenance. |
| Logical identity and transport | A checked identity supports its permitted substitution/transport. | A new conversion rule or equality of all identity proofs. |
| Executable realization | Relevant data and control have a checked implementation of the selected meaning. | That a mathematical inhabitant automatically has an algorithm. |
| Constant materialization | Admitted computation or a checked executable realization provides the exact representable value to emit. | That having a runtime layout is sufficient. |
| Assumption admission | The receiver accepts the exact assumptions for this claim and role. | Statement fidelity, axiom consistency, or unrelated runtime authority. |

## Logical proofs and mathematical witnesses

This section uses kernel notation, not Omega source syntax:

```text
A : Type u                     a mathematical type
P : Strict v                   a strict logical proposition
p : P, q : P                   proofs of the same proposition
p ≡ q : P                      strict proof irrelevance
w : Σ (x : A). B(x)             a witness package with an accessible first field
Nonempty A = squash A          existence without ordinary witness extraction
Id A x y                       proof-relevant mathematical identity
```

The sealed core declaration `|proof|::Identity::<T>(left, right)` exposes
`Id T left right` explicitly under
[data identity in facts](contracts.md#data-identity-in-facts). Value `==` keeps
its selected comparison in every context; relating it to identity requires a
checked bridge law, never a contextual conversion.

Sort formation and elimination govern whether proof irrelevance applies—not
whether code is generated or handwritten, runtime or erased, or in a particular
weakening class. Strict irrelevance applies only when the complete statement
applications match. It never identifies different statements, Type witnesses,
selected declarations, resource occurrences, or assumption records.

General identity is intensional and proof-relevant, with reflexivity and
dependent elimination. This is the relevant extension from section 4.3 of the
reference paper (not part of sections 3.1–3.6); the
[inductive profile](inductive_profile.md#primitive-rules) states its rules. The
core has no equality reflection, automatic UIP/K, or rule making proof-relevant
equality proofs irrelevant. Systems type identity, IEEE comparisons, and
mathematical identity keep distinct meanings. An arithmetic certificate must
interpret an operation's actual meaning and cannot replace floating-point
comparison with reflexive mathematical equality.

Ratified 2026-11-06: identity of a raw IEEE `f32` or `f64` value preserves its
exact format and every representation bit, including signed zero and NaN sign,
payload, and encoding distinctions. The carrier model and identity eliminator
must justify substitution inside bit-observing operations. Equality of
payload-erased `FloatMeaning` projections is weaker and cannot establish raw
source identity. Aggregate identity stays typed value identity—not bytewise
equality of record padding, addresses, or unrelated storage—with float fields
following the raw-carrier rule. See
[float relations](../terminal-psi/mathematical_values.md#float-equality-and-source-identity).

Strict elimination follows the calculus's exact rules. Neither "no strict
proof ever eliminates into Type" nor "one constructor permits elimination" is
an accurate implementation rule. Squashed existence does not permit ordinary
witness extraction; a separately admitted choice assumption may provide a
mathematical witness without giving an executable algorithm.

`[erased]` marks a binding's runtime relevance, not its logical sort. An erased
Type witness keeps its subjects, identity, multiplicity, validity, and custody.
Logical irrelevance cannot manufacture or duplicate an owned capability. Mapping
program ownership into mathematics must preserve those obligations; an
unrestricted mathematical function cannot produce runtime capabilities.

## Universes, functions and recursion

Mathematical functions and predicates range over all eligible values, including
types at declared universe levels—not just executable machine symbols.
Universe-polymorphic declarations keep explicit, checked levels in the core; an
elaborator may solve level constraints, but the checker never trusts its
guesses. There is no self-typing universal type.

Dependent function application, capture-avoiding substitution, mathematical
conversion, and dependent pairs belong to this core. Where induction is needed,
general data declarations elaborate to
[checked inductive declarations](inductive_profile.md#native-inductive-declarations):
the kernel validates each declaration and derives its recursor, while
elaboration must preserve the source declaration's meaning. Mathematical
induction allocates no runtime storage.

Termination separates four things: the measure value, a proof that it decreases,
accessibility evidence used in a mathematical definition, and executable control
flow. Runtime tail recursion lowers to constant-stack iteration, but that
lowering determines neither the denotation's recursion principle nor the sort of
accessibility evidence. Any eliminator that computes by inspecting evidence must
satisfy the relevant rules for that computation.

A decreasing measure proves termination—not what the function computes or that
loop lowering is faithful. A well-founded mathematical denotation and an emitted
loop require checked correspondence in addition to termination.

## Mathematical values are not executable promises

An admitted mathematical declaration may return a Type value without an
algorithm—for example, a chosen member of a nonempty subset of `u32`. Using a
runtime-representable carrier neither forbids ordinary mathematics nor
authorizes materializing the chosen value.

The checked representation must distinguish mathematical assumptions from
executable declarations and checked realizations. Reusing a boundary spelling is
a source-elaboration choice, never permission to report an axiom as an ordinary
missing provider. Diagnose computational misuse at its source use and preserve
that check through evaluation and lowering.

Proof-only references create no executable demand, whereas relevant data and
control dependencies do: a branch controlled by a noncomputable choice does not
become executable just because both branches return constants. This check
composes across calls and control flow, not just arithmetic operands. Omega adds
no `Noncomputable` domain, cast-away annotation, or blanket ban on mathematical
values of representable types.

An independently checked simplification or executable realization can remove a
computational dependency or implement a specific use, provided it proves the
required correspondence rather than merely asserting that some implementation
exists. The resulting executable keeps the appropriate assumption closure.
Normal mathematical terms stuck on opaque axioms do not indicate looping; valid
proof checking and failed materialization can coexist.

## Assumptions and calculus identity

The calculus fixes formation, conversion, and elimination. Additional axioms
enter as named assumptions with exact statements, never as switches that alter
conversion. Choice, extensionality, and axiomatic univalence each require exact
types and receiving grants; naming them proves neither mutual consistency nor
license for unrestricted variants. Omega does not select native cubical
computation: admitting univalence does not make its transports compute.

For every checked root declaration, compute assumption closure over the full
reachable checked declaration graph: its statement and type, body/evidence,
referenced declarations, and their types and dependencies. Collecting names only
from a normalized proof or only during unfolding is wrong. Unused package
declarations and discarded proof-search attempts are not roots.

Keep this closure independent of conversion, strict irrelevance, erasure, and
optimization—none of those may drop a recorded dependency. A replacement proof
with a different dependency record is checked and published as separate
evidence rather than rewriting existing provenance. Receivers apply policy to
the exact closure and claim role: accepting an assumption for mathematical
exploration does not accept it for a safety or refinement claim.

Axiom count does not order trust. A checked derivation replacing an assumed law
keeps its own actual closure, which need not be a subset of the replaced law's
dependencies; fewer named assumptions do not imply a weaker commitment. Closure
tracking makes dependencies and policy checks auditable, without certifying
logical strength or consistency. For instance, deriving quotient effectivity
from extensionality or univalence records those dependencies, whereas assuming
effectivity directly records its own; neither route silently replaces the other.

The checker rejects unknown calculus identities. Bridging two concrete profiles
requires a checked interpretation—similar syntax, shared digests, or passing
tests are not enough. This specification implies no general checker-plugin
interface.

## Implementation and independent checking

Psi owns mathematical terms, declaration checking, source elaboration, and
target-neutral proof evidence. Elaboration, LLM authorship, tactics, and search
are untrusted producers: they supply evidence that the kernel checks against an
independently established question. The kernel checks formation, typing,
permitted conversion, and declaration rules; it never accepts a producer's
Boolean success flag.

Specialized arithmetic and contract automation may serve as untrusted producers
or explicitly justified checked rules, but must not grow a parallel notion of
truth. Mapping them into the common core must preserve their numeric and
operational meanings. Terminal obligations and native refinement keep distinct
subjects; [fact validity](../terminal-psi/fact_validity.md) governs which
premises a Terminal obligation may use. Picking a mathematical core neither
proves an operational interpretation nor builds a general proof kernel out of a
bootstrap checker.

### Admitting an arithmetic rule

Named decision: `kernel-rule-admission`, settled 2026-11-12.

An arithmetic fact belongs in the kernel as a theorem whose proof the core
checks; that adds nothing to what is trusted and needs no approval. Until the
core can check such a proof, a lane may add the fact to the certificate kernel
as a provisional rule, as ordinary implementation work, when all six conditions
hold:

1. **A program needs it.** The change names a program whose proof cannot be
   checked without the rule. Never add a rule on speculation.
2. **A general method is preferred.** Where a definition or single method covers
   a whole class, add that instead of a one-off fact (for example, division and
   remainder by their defining equation, or bitwise operations by evaluation at
   their width). Reserve one-off facts for classes with no such method, such as
   products of two non-literal values.
3. **Its conditions are exact.** The rule states every side condition it needs:
   sign, width, nonzero divisor, and absence of overflow.
4. **It is tested against arithmetic.** A test checks the rule's statement
   against computed arithmetic over every value of a small width, paired with a
   program the rule proves and a near-miss it must refuse.
5. **It lands alone.** One rule per pull request, with its row in the kernel's
   rule table.
6. **It is recorded as trusted.** The row is marked provisional (believed, not
   derived). A checked proof must replace every provisional row once the core
   can check one; none may remain when the kernel is claimed verified.

Changing the mathematical core, or accepting a new kind of evidence the kernel
does not check itself (such as an external solver's verdict or a new class of
assumption), still requires owner approval.

Independent checking removes trust in the proof producer, but humans must still
review whether a statement says what they intend and whether its assumptions are
acceptable. Neither LLM confidence nor kernel acceptance proves either. Kernel
size, conversion cost, and bootstrap feasibility require measurement; the sort
choice gives no performance guarantee.

## Bootstrap and foreign proof producers

Bootstrap construction evidence and application proof checking address different
subjects. The bootstrap
[encoding acceptance contract](/tests/bootstrap/proofs/beta_encoding/ACCEPTANCE.md)
fixes a concrete source-to-tape equation, not universal compiler correctness or
application safety. Application proof checking neither enables nor waives
bootstrap evidence.

Share a checker, format, or isolated kernel subset only when doing so lowers
total audit and implementation cost while covering the required claims, with
explicit justification for isolation and dependencies. Neither expand the
bootstrap checker into general mathematics just for uniformity nor keep separate
machinery just because it already exists. Construction correctness and general
kernel soundness stay distinct obligations.

Foreign tools may translate proofs into the common calculus without becoming
trusted checkers. Matching statements are not enough: definitions, rules,
conversion, and assumptions require a checked interpretation. Demonstrate one
concrete import before claiming interoperability; this contract implies neither
full-corpus import nor any new foundational axiom.

## Migration acceptance

Each item requires both a valid derivation and an invalid control:

- A universe-polymorphic theorem over arbitrary predicates, with dependent
  witness packages, identity transport, and inductive reasoning.
- Two strict proofs of the same statement convert; differing subjects and
  distinct relevant witnesses do not collapse; erased ownership stays checked.
- Squashed existence and an admitted choice over `u32` work mathematically;
  unjustified executable extraction and choice-dependent control reject.
- A theorem whose statement references an axiom-dependent definition keeps that
  assumption even when its proof never unfolds the definition.
- A terminating machine with a well-founded denotation lowers to a loop with
  checked correspondence; a wrong accumulator update that still decreases the
  measure fails correctness rather than riding on termination.
- A theorem-dependent program obligation checks under the exact profile and
  assumptions, rejecting goal substitution and missing dependencies; quotient
  analysis also exercises the selected quotient interface and its exact admitted
  or proved laws.

These controls discriminate specific failure modes; they do not prove
consistency or mathematical completeness.
[Mathematical source forms](mathematical_bindings.md) are settled, though their
checked elaboration remains required. Neither anonymous machines nor optional
formula-naming proposals are prerequisites.
