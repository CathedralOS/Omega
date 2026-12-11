# Proofs, evidence and quotients lane

The owner paused this lane on 2026-11-11 after an outside review and resumed it
on 2026-11-12 (see [check on the lowered form](check_on_lowered_form.md)). Only
Slice 1 is built.

Staging plan (2026-11-11) for one of the five lanes in the first parallel group
of [check on the lowered form](check_on_lowered_form.md), scoped like the
[places foundation lane](places_foundation_lane.md). The owner authorized
starting it ahead of route one's gate.

Right now, the new checker rejects every program that writes a proof. Any
`[erased]` binding, theorem citation, named proposition, identity claim, or
quotient returns `Unsupported`. This lane adds those constructs to the
lowered-form checker: each lowers by structure, and the single prover checks
every obligation with a kernel-verified proof evidence. It adds no second prover
and no unverified assumptions.

Most proof programs still cannot pass this lane alone because they lack a
program entry or use printing, borrows, or generic data. We therefore measure
progress by the refusals removed and by unit tests on closed machine bodies.

## Scope

### In, by slice

Each slice lands on its own in dependency order, so each builds on the one
before it.

| Slice | Source construct | Lowered form | Specification |
| --- | --- | --- | --- |
| 1 | `[erased]` scalar formals and locals, and the term a call supplies for an erased formal | `MachineContract::erased_scalar_formals`; the call's `erased_arguments` as `ScalarTerm`; no operation | [proof contracts](../../spec/proofs/contracts.md#explicit-erased-bindings): "The binding remains in checking and semantic identity but contributes no runtime field, address, read, or cleanup." |
| 2 | A runtime expression reading an erased binding, rejected here | A program refusal at the read | same section: "it cannot determine runtime data or control." |
| 3 | A theorem cited as a statement call: a resultless machine whose `ensures` the caller imports after proving its `requires` | `CallUnit` while the callee has a runtime body; the callee's `ensures` as `CalleeGuarantee` knowledge | [citation and induction](../../spec/proofs/contracts.md#citation-and-induction): "Establish its `requires` under exact operand substitution before importing its `ensures`; erase the call if fact-only." |
| 4 | Erased terms that compute (`keep(count, offset + 1)`), with formation checks as obligations | A term in `erased_arguments`; one obligation per partial operation | [total arithmetic](../../spec/proofs/contracts.md#total-arithmetic): "Exact operations discharge representability before formation." |
| 5 | Erased record formals, erased data fields, and literals supplying them | `erased_proof_formals`, `ProofTerm::Construction`; erased fields left out of the structural type graph | proof contracts: "Erased fields need not enter the executable structural-type graph; layout skips them before ABI classification. Semantic fingerprints retain them." |
| 6 | Named mathematical definitions and propositions in clauses (`let greater_than(limit, value): core::Strict<0> = value > limit;`), unfolded | The clause's proposition after unfolding; no operation | [mathematical bindings](../../spec/proofs/mathematical_bindings.md#named-mathematical-definitions): "It introduces a transparent checked term definition. Naming a proposition does not prove it". |
| 7 | Structural `==` between records and sums in clauses and bodies | Conjunction of selected field comparisons over values and `StructuralCaseMembership` for tags | proof contracts: "a true record comparison yields each selected field comparison; sum comparisons retain tag agreement and the active payload case." |
| 8 | Payload access where all other cases are refuted, and a dead arm discharged by proof | The places lane's payload check, with refutation as a kernel-checked goal | [structural access](../../spec/terminal-psi/structural_access.md#store-vocabulary): "Otherwise the case holds when every other declared case of that sum is refuted." |
| 9 | Boundary machines and `boundary let` as assumptions, reporting their transitive closure | Knowledge justified by the callee's contract and marked as assuming it | [axioms and receiving policy](../../spec/proofs/contracts.md#axioms-and-receiving-policy): "A bodyless boundary machine's `ensures` is an axiom claim until admitted, not a checked theorem." |
| 10 | Calls as denotational terms in clauses (`ensures minus(left, delta) == minus(right, delta)`), with call congruence | Application term form; congruence as a kernel rule (or report its absence) | proof contracts: "Repeated admitted pure comparisons with the same selected operation and exact unchanged arguments have the same Boolean denotation." |
| 11 | Quotients: `as Quotient`, `Quotient::lift`, and `Quotient::define` with congruence and transport theorems | Ordinary checked bodies; correspondence stays a checking judgment only | [quotients](../../spec/proofs/quotients.md#quotient-correspondence-judgment): "The correspondence is a checking judgment only. Terminal Psi does not retain it, and it grants no executable operation". |

Slices 1–5 need no new kernel rules because their goals are integer orders and
equalities the route-one prover already handles. Slices 6–8 add proposition
forms and may need field-wise equality splitting in the prover. Slices 9–11 need
term forms and rules the kernel may lack; each checks first and reports any
missing kernel rule in its PR before building on it.

### Out

| Construct | Owner |
| --- | --- |
| Proof-only recursion, ranking and induction (`Nat`, `Ordinal`) | loops, recursion and termination |
| Trait laws, conformance evidence, generic theorems, universe levels | generics and traits |
| Float meaning, `embed`, policy operators in terms | integers, floats, casts and domains |
| Domain predicates and named domains as clause facts | integers, floats, casts and domains |
| Witness bundles and squash over generic data | generics and traits, after slice 5 |
| References to erased bindings, erased array extents | references and loans; slices, collections, indices and text |

The checker refuses everything out of scope as `Unsupported` with a detail
naming the construct, and skips nothing.

## How the lane keeps one route

- **No new tables or justifications inside a slice.** An erased actual is a
  term, which `Actual` cannot hold. Slice 1 reads it from the lowered call in
  Terminal Psi and logs the gap in the check-tables README. If a slice needs a
  new `Justification` (such as Slice 9 for assumptions), propose it in its own
  PR first.
- **One prover.** Every goal goes through `Prover::prove` and
  `verify_obligation`. Unfolding definitions, substituting erased terms, and
  expanding structural equalities all run beforehand, so the prover sees only
  values and propositions.
- **Knowledge describes values.** A structural comparison exposes the field
  comparisons it selected. An explicit `core\Identity::<Value>` states kernel `Id`
  over its two operands. For a concrete record fully determined by its fields,
  the checker combines valid field identity proofs into a record identity proof
  under the [record identity rule](../../spec/proofs/contracts.md#record-identity-from-field-identities).
  When a citation passes a value through storage, its proof applies to the value
  supplied at that call. Deriving identity from an executable comparison needs
  checked evidence ([Data identity in facts](../../spec/proofs/contracts.md#data-identity-in-facts)).
- **Identity is fixed upstream.** Every definition, proposition, theorem, and
  quotient operation uses its resolved symbol. If typed trees carry only a
  spelling, fix the upstream stage that dropped it or refuse the program.

## Measures and acceptance

Each slice reports:

1. **Kernel-checked evidence** per obligation kind, with its denominator.
2. **Decisions keyed on text: 0. Silent drops: 0. Routes per obligation
   kind: 1.**
3. **Lines added**, separating production code from tests.
4. **A must-reject twin** for each construct, differing only in the construct's
   own input.
5. **The error the programmer sees.** For every must-reject program the slice
   handles, record whether the new route rejects it, whether the message names
   the failing obligation, and whether it points to the source construct, to
   another site, or is `Unpositioned` (with the reason). List and explain every
   miss, including when the lowered form lacks enough data to point to source.

A proof found once can be reused, but every consumer rechecks it against its own
goal (`specialization-proof_evidence-reuse`;
`terminal_psi_to_terminal_psi::reverify`, `#2309`). Never trust a pass from an
earlier compile as a check; searching again is always allowed.

## Dependencies

| PR | What the lane needs from it | If it does not land |
| --- | --- | --- |
| `#2317` join predicates, crash coverage, `result` renamed at a call | Slices 3+ use callee guarantees naming `result`; it also updates `substitute`, which slice 1 extends | Slice 1 merges with it manually; slice 3 waits |
| `#2309` saved-proof re-verification | Not needed; it splits `discharge`'s per-machine steps, which this lane follows | None |
| `#2362` data `requires` on the lowered form | Slice 5 touches the same data declarations | Slice 5 follows it |
| A per-machine elaboration root for programs with no entry (`#2312` leaves it open) | Most proof fixtures bind no entry | Measure those constructs on closed bodies only |
