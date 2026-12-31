# Unified native inductive profile

## Scope and checking authority

Omega uses unified native inductive declarations in the mathematical kernel.
Plain recursive `data`, indexed families, and mutually recursive blocks all go
through one checked declaration mechanism. For example, core declares `Nat` with
`Zero` and `Succ(prev: Nat)` cases, and the kernel derives induction directly
from those constructors—no boundary declaration, runtime layout, or foreign
binding is needed.

This profile extends the [predicative reference core](foundation.md) with typed
function eta, relevant identity, the two-element type, and checked inductive
declarations. Source binders follow the
[mathematical source contract](mathematical_bindings.md).

Claiming a complete verified profile requires checked rules, a combined
metatheoretic justification, and faithful source integration. Neither a profile
name nor passing examples satisfy those obligations.

All notation here is kernel mathematics. `=` is the relevant identity type; `≡`
is definitional conversion. Level variables are explicit and checked. The
reference core's formation, substitution, conversion, and strict-layer rules
stay in force; these extensions add neither universe resizing nor equality
reflection.

## Typed function eta

Conversion includes dependent-function eta at one checked function type:

```text
Γ ⊢ function : Π(input : Domain). Codomain(input)    input is fresh for Γ and function
──────────────────────────────────────────────────────────────────────────────────────
Γ ⊢ (input ↦ function(input)) ≡ function : Π(input : Domain). Codomain(input)
```

The premise requires the dependent function type to be well-formed. Both terms
must check at that exact type, with the same domain, dependent codomain, and
level application. The rule covers every Π sort combination the reference core
admits and creates no new function types or elimination rules. For a strict
function type, proof irrelevance already equates its inhabitants.

Typedness is essential. This rule is a typed conversion judgment, not an
unrestricted syntactic rewrite that strips any `input ↦ function(input)` wrapper. It does not
grant function extensionality (equality from pointwise proofs), equality
reflection, K/UIP, or any new mathematical assumption. Assumption closure stays
independent of conversion. This rule introduces no source lambda, anonymous
machine, function-pointer identity rule, or runtime optimization.

Typed function eta explicitly extends the reference core's function beta and
pair eta. Its combined metatheory must cover substitution, preservation,
normalization, and decidable conversion across relevant/strict contexts and
checked levels. The conversion algorithm must be justified against this typed
judgment; success in another proof assistant does not count.

## Primitive rules

| Former | Formation and introduction | Elimination and computation |
| --- | --- | --- |
| `Id` | For `Carrier : Type level` and `left, right : Carrier`, `Id Carrier left right : Type level`; `refl left : Id Carrier left left`. | Dependent identity elimination `J`, computing only on reflexivity. No K/UIP or identity-proof irrelevance. |
| `Two` | `Two : Type 0`, with `zero, one : Two`. | Dependent case analysis, computing to the corresponding branch on each constructor. |

For fixed `Carrier` and `source : Carrier`, identity elimination takes
`Motive : (target : Carrier) → Id Carrier source target → Type motive_level` and `base : Motive(source, refl source)`:

```text
J(Motive, base, target, equality) : Motive(target, equality)
J(Motive, base, source, refl source) ≡ base
```

For `Motive : Two → Type motive_level`, `zero_branch : Motive(zero)` and `one_branch : Motive(one)`:

```text
caseTwo(Motive, zero_branch, one_branch, value) : Motive(value)
caseTwo(Motive, zero_branch, one_branch, zero) ≡ zero_branch
caseTwo(Motive, zero_branch, one_branch, one)  ≡ one_branch
```

The kernel checks the motive's universe level independently. Both `Id` and `Two`
elimination target relevant `Type`; strict targets go through `Box` and
unboxing. Relevant empty and unit types still derive from strict empty/unit and
boxing.

The source rules for [reflexivity and identity elimination](mathematical_bindings.md#constructing-and-using-identity-proofs)
use these same computation rules. Ordinary mathematical `match` on Boolean
truth uses `caseTwo` with the false branch at zero and the true branch at
one. Check a dependent result at the corresponding constructor in each arm.
Preserve the source carrier's type identity when interpreting its truth.

## Native inductive declarations

The kernel validates each declaration block before adding its families,
constructors, and dependent induction principles (recursors) to the signature.
One mechanism handles plain types, uniformly parameterized types such as
`Seq<Element>`, value-indexed families such as `Vector<Length, Total>`, and mutual
blocks. Every constructor must return its declared family with the uniform
parameters and well-typed result indices. The kernel checks payload types,
universe bounds, and strict positivity of every recursive occurrence across the
whole block; a recursive occurrence in the input of a stored function fails
positivity.

From an admitted block, the kernel derives each recursor's type and constructor
computation rules. Eliminating a constructor reduces to its branch applied to
the constructor arguments and the induction hypotheses for its recursive
children at their actual indices. For `Nat`, the `Zero` branch gets no induction
hypothesis and the `Succ(prev)` branch gets one for `prev`. In a mutual block,
each hypothesis uses its child's family and motive. Eliminating a neutral
scrutinee may stay neutral. A proof artifact cannot add a reduction rule just by
naming a recursor.

## Declaration correspondence and strict logic

Elaboration must preserve each source declaration's nominal identity, binders,
parameters, indices, payloads, recursive uses, and case-conditional
default-domain predicates, which keep their normal construction and elimination
obligations. The compiler must independently verify that the elaborated kernel
declaration matches the source declaration; kernel admission alone checks only
the declaration it receives. Data layout, ownership, and source visibility
follow their existing rules.

Inductive families live in relevant `Type`. Logical derivations can pair a
relevant family with `Squash` when only existence matters; native induction
creates no way to extract a relevant witness from strict evidence. Diagnostics
must pinpoint the offending declaration, field, or index and separate invalid
source from unsupported elaboration or malformed compiler evidence.

## Required evidence and measurements

Before claiming coverage, demonstrate length-indexed vectors, derivations
indexed by context and conclusion, mutual families, and nested strictly positive
data, including case type equalities and payload couplings. Test both positive
cases (dependent induction and constructor computation) and negative cases
(negative recursion, invalid universe constraints, and unauthorized strict
elimination).

Constructor-computation tests must expose the constructor while keeping its
child function neutral, not only an already-expanded lambda. Cover dependent
motives, fresh-binder renaming, and every admitted Π sort combination. Reject
mismatched function types and variable capture; eta alone must not turn
pointwise equality into function equality. The eliminator need not reduce on an
entirely neutral tree, and passing concrete evaluation does not replace the
general constructor-computation check.

Justify substitution, preservation, normalization, and decidable conversion for
admitted blocks and their reductions alongside the rest of the calculus. The
[kernel metatheory](kernel_metatheory.md#native-inductive-declarations-and-scheme-correspondence)
gives that combined argument. End-to-end acceptance checks authored declarations
through elaboration and Psi publication/consumption under the existing admission
rules. Every change must preserve constructor computation, induction, index
checks, and rejection of malformed declarations and forged recursors. Track
conversion steps, allocations, and checking time on the same declarations and
proofs.
