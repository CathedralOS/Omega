# Owner Questions

Only the two owners, Zac and Jarod, answer an entry. An owner's word in a
session is the ruling. To close an answered question at the owner's direction,
update the governing documentation or specification, point existing references
there, and remove the question from this queue in the same PR. Track any
remaining implementation work in the owning task.

Only unresolved owner-level language or architecture decisions belong here.
Settled decisions live in the specification and language guide; implementation
and deliberately deferred research live in `TASKS.md`. Questions are numbered
consecutively; pruning or adding one requires updating every repository
reference in the same change.

Question numbers are mutable queue positions, not permanent decision identities.
Code, canaries, and settled documentation must cite a stable named decision or
the governing guide section rather than an owner-question number. A settled
decision's durable identity does not change when this queue is pruned.

Psi representation and encoding design is delegated; human review is deferred
under [the current policy](source-rust/subsystems/compiler/psi/README.md#changes-to-psi).
Missing IR operations or a schema change needed for accepted behavior are
implementation work, not owner questions.

Before a proposed surface becomes an owner question, audit whether it is
implemented, whether any authored source uses it, and whether ordinary Omega
already expresses the customer. An unimplemented, unused spelling that adds no
capability beyond existing checked machines is retired rather than redesigned.
Hypothetical future utility does not by itself preserve syntax; a concrete
customer requiring a distinct capability may propose a new surface later.

Every `OWNER-BLOCKED` escalation must name an independently motivated product
requirement or credible external use case. Existing corpus use is not required.
A test, experiment, benchmark, or implementation task cannot be the sole
motivation, and machinery introduced only to support such work is removed or
kept non-authoritative rather than promoted into an owner decision.

Application ports, including Squalr, are implementation customers, not a separate
class of owner questions. Port shape, API adaptation, missing library operations,
and compiler rejections stay with the implementer under the existing contracts.
Escalate only a specific unresolved language, architecture, or trust rule, citing
the contracts that leave it open. The application may motivate that question;
its name or a workaround does not establish one. Do not ask the owner to approve
ordinary port choices or treat a workaround as permission to reduce acceptance.

Apply the same test to security machinery. Omega owns only claims it can
enforce at its actual compiler, package, and artifact boundaries. A proposal
that merely restates host operating-system, credential, transport, or operator
trust must be deleted or delegated to that owner rather than dressed as an
Omega guarantee. If the boundary or enforceable claim is genuinely ambiguous,
promote that narrow ambiguity here before adding machinery.

Bootstrap construction follows the owner's [variant mandate](bootstrap/MINIMIZATION.md).
Architecture exploration and implementation within that mandate are delegated.
Unresolved changes outside it belong in [OWNER_QUESTIONS_BOOTSTRAP.md](OWNER_QUESTIONS_BOOTSTRAP.md).
This file continues to own product-language questions.

Name the contracts checked and found silent. A question that cannot cite them
has not shown its decision is open. Specifications are organized by mechanism
while questions arrive by symptom, so the answering clause is routinely in a
document whose subject is not the question's: a containment rule sits with
activation inputs rather than with the vocabulary it confines, and an
instantiation rule sits with contract import rather than with the value class
it instantiates. A reviewer verifies those citations before the framing.

## Open questions

### 1. Must a count/address `as` cast rest on a stated address model, or may the checker use the address width its route already has?

- **Customer:** Code that turns a number into an address or back: a kernel building a physical address from a page-table entry, a memory scanner converting a scanned address to a `u64` to print or store it, an allocator computing a region's end. [Cathedral](https://github.com/CathedralOS/Cathedral)'s physical-address conversions and Squalr's scan results both do this. The probes `samples/cli/probes/exact_address_conversion` and `samples/cli/probes/address_model_package` write `requires address::Bound == 18446744073709551616` on every machine that converts, including the program entry.
- **Contracts checked:** [counts and addresses, separate roles](wiki/spec/language/counts_and_addresses.md#separate-roles) ("No global width equality or ordering relates counts to addresses … Interpreting a count as address geometry requires an occurrence-specific fit proof"), [bounds and lowering](wiki/spec/language/counts_and_addresses.md#bounds-and-lowering) ("Exact narrowing requires positive evidence that the value fits"), [carrier casts](wiki/spec/language/domains.md#carrier-casts) ("exact widening, or narrowing with representability proved"), [integer certificates](wiki/spec/terminal-psi/integer_certificates.md) (`IntegerCarrierBound`: for an `address` value "accept `0 <= value` independently of target selection. Its mathematical form bounds `MathValue` by the exact retained carrier endpoints, including an address model's width"), and the checker's own contract test `a_clause_states_the_address_bound_as_a_mathematical_integer` ("true at the width the route gives `address`, false at any other").
- **Ambiguity:** The language page says equal widths relate nothing and each conversion needs its own fit proof. The certificate page lets a proof use the address carrier's exact endpoints. The lowered form gives `address` one 64-bit carrier and reads `address::Bound` as the literal `2^64`, so today the fit of `value as address` for a `u64` is true by the carrier alone and `requires address::Bound == 2^64` adds nothing a proof uses. No page says whether that premise is required before a conversion may rely on the address width. The earlier tree-form checker, since removed, required it: `requires value <= 4096 { value as address }` was refused and the same machine with the `address::Bound` premise was accepted.
- **Options:**
  1. **The route's address carrier is the fit evidence (implemented now):** a conversion is accepted when the value provably lies in the destination under the address carrier the compilation uses. `u64 as address` and `address as u64` need no premise on today's six 64-bit targets; `address as u32`, a signed source and a `u128` source still owe a proof. A program that converts without a premise is refused when compiled for a route with a narrower address, at the cast.
  2. **A conversion may use the address width only under a stated premise (recommended if portability across address models is a goal):** `address::Bound` is symbolic in proofs. `value as address` needs `embed(value) < address::Bound` from a premise such as `requires address::Bound == 2^64` or from an address witness, and the target binding discharges the entry's premise. This needs a symbolic bound in the proof vocabulary and Psi encoding, and every converting machine must state its model, as the two probes already do.
  3. **Counts and addresses never convert by `as`:** conversions go through named core machines with explicit contracts. The probes and the ports are rewritten.
- **Status:** Raised from the address-cast work (2026-12-04). The compiler implements option 1 because it follows from the carrier the lowered form already has and accepts no conversion that changes a value; option 2 would later refuse programs option 1 accepts. Awaiting Zac + Jarod ruling.

### 2. May the checker certify a bound on a product of two bounded values, such as `n * n >= n` for `1 <= n`?

- **Customer:** Loop and recursion invariants that relate a counter to a quadratic total: a triangular-number accumulator (`2 * acc + n * (n + 1) <= 10100` while `n` counts down), the size of packed triangular matrix storage, a pairwise-comparison budget `i * (i - 1) / 2`. The probe `samples/cli/probes/invariant_recursion` recurses as `triangle(n - 1, acc + n)` under `requires n <= 100, acc <= 5050, 2 * acc + n * (n + 1) <= 10100` and is refused. The checker already proves the third clause at the recursive call, because both sides have the same polynomial form. It cannot prove `acc + n <= 5050`: that follows from the invariant only because `n * n >= n` when `n >= 1`.
- **Contracts checked:** [required automatic discharge, beyond the floor](wiki/spec/proofs/contracts.md#required-automatic-discharge) ("nonlinear facts beyond propagated ranges … lie outside the floor. A checker may still prove them"; "Floor discharges emit the same kernel-checked certificates from the elementary rules"), [elementary certificate rules](wiki/spec/terminal-psi/integer_certificates.md#elementary-certificate-rules) (no rule orders a product by its factors; the closed relation primitive compares ring normal forms, so it treats `n * n` and `n` as unrelated terms), [`IntegerAffineBound`](wiki/spec/terminal-psi/integer_certificates.md#integeraffinebound) (bounds a product only by literal endpoints, giving `1 <= n * n <= 10000`, which does not order it against `n`), and the [certificate rule table](wiki/spec/proofs/classicality.md), whose provisional rows (`IntegerMultipleRemainder` and others) each needed a page entry.
- **Ambiguity:** The contracts page lets a checker prove this goal, and the certificate page leaves no rule that could carry the proof. A checker cannot add a rule the spec does not list, so the program is refused no matter how good the search is.
- **Options:**
  1. **Add a product-order rule (recommended):** a provisional row `IntegerMultiplyOrder`: from mathematical `0 <= a` and `b <= c`, conclude `a * b <= a * c` (and the mirrored form for the left factor). With `1 <= n` it gives `n * 1 <= n * n`, and the rest of `acc + n <= 5050` is linear order reasoning. The rule is constructive and works over mathematical integers, so carrier bounds are untouched. The probe compiles as written.
  2. **Add a bilinear-envelope rule:** from `la <= a <= ua` and `lb <= b <= ub`, conclude the four McCormick bounds on `a * b`. This covers more products in one step, but its certificate carries four literal products and is harder to review.
  3. **Keep nonlinear order outside certificates:** programs state the fact themselves, for example `requires n * n >= n` or a cited lemma, and the probe adds that clause.
- **Status:** Raised from the `invariant_recursion` probe (2026-12-04). Nothing is implemented; the probe stays refused until a ruling.

<a id="generic-machine-callback-instantiation"></a>

### 3. May a generic machine fill a non-generic callback binder by instantiating its static parameters from the binder's signature?

- **Customer:** A helper that takes one callback for buffers of a fixed length and is handed a general machine written for any length: a checksum over `[u8; N]` passed where `machine(value: @[u8; 16]) -> u64` is expected, or a codec stage selected per frame size. The facts family `named_const_callable_family` (18 programs) passes `measure<'borrow, const Length: u64>(value: @'borrow [u8; Length]) -> u64` to `apply<const Count: u64, const Callback: CountedCallback<Count>>`, where `data CountedCallback<const Count: u64> = machine(value: @[u8; Count]) -> u64`, written `apply::<FOUR, measure>(@four)`.
- **Contracts checked:** [generics, nested contracts and proof families](wiki/spec/language/generics.md#nested-contracts-and-proof-families) ("Parameters on the alias name are supplied when naming the type; parameters on the signature are supplied when calling the callback"; "Selected arguments must satisfy the full callable contract"), [generics, invocation-lifetime families](wiki/spec/language/generics.md#invocation-lifetime-families) (lifetime binders match by fresh instantiation; "Type-generic callable families similarly check every admitted type alternative. Consumers prove each demanded application fits the declared family rather than inferring an interface from current uses"), and stage 04 `passes/specialization/conformances/callable_binder.rs` `binder_shape`, which requires the callback and the binder to declare the same static parameters and refuses with "its static parameters do not match the binder's".
- **Ambiguity:** The pages say how a callable type's own signature parameters are supplied and that a selected argument must satisfy the full contract, but none says whether naming a generic machine without its static arguments, where the binder has none, instantiates it from the binder's parameter types (`Length := Count`) or is refused. The lifetime rule creates fresh binders for invocation lifetimes, which suggests matching by instantiation, while "rather than inferring an interface" suggests refusal.
- **Options:**
  1. **Instantiate from the binder (recommended):** when every static parameter of the supplied machine is fixed by matching its parameter and result types against the binder's closed signature, the argument names that instance (`measure::<Count>`), and the full contract is then checked as for any selected callable. A parameter the signature does not fix is still refused. The 18 programs are accepted as written.
  2. **Require the instance to be written:** the argument must name a non-generic callable, so the programs write `apply::<FOUR, measure::<FOUR>>(@four)`. The binder matcher stays as it is.
  3. **Require a generic binder:** the binder declares the parameter on its signature (`machine<const Length: u64>(value: @[u8; Length]) -> u64`) and `apply` supplies it at the call (`Callback::<Count>(value)`).
- **Status:** Raised from the `named_const_callable_family` sample failures (2026-12-04); awaiting Zac + Jarod ruling.

### 5. Does a recast of one borrowed array element to a wider record borrow the bytes that record covers?

- **Customer:** Code that reads a fixed-layout record sitting at an offset inside a byte buffer, such as a packet header, a descriptor ring entry or a file-format record, by viewing the bytes in place instead of copying them. The facts family `reference_recast_backing_footprint` (18 programs) writes `let view: @Pair = @bytes[1] as @Pair;` over a live `[u8; 4]`, where `Pair` is two `u8` fields, and expects the view to cover bytes 1 and 2 and to block a write to `bytes[2]` while it lives. The probe `samples/cli/probes/descriptor_walk` writes `@main.buf[off] as @Desc` over a `[u8; 48]` buffer the same way.
- **Contracts checked:** [recasts, access authority and concurrent observation](wiki/spec/layouts/recasts.md#access-authority-and-concurrent-observation) ("Every storage operation enabled by the target view must be authorized by the source access and its established evidence. A recast cannot add read, write, or concurrent-mutation permission"), [recasts, shared and mutable views](wiki/spec/layouts/recasts.md#shared-and-mutable-views) ("A runtime byte offset needs proved alignment congruence before supporting multi-byte elements"), and the checker test `representation_views.rs` ("One borrowed byte does not grant access to its siblings"), which expects `@receiver.stat_buf[0] as @...` to be refused. Today stage 06 `storage/places/loans/formation.rs` refuses every such recast as an internal error, "reference formation changes its captured referent type".
- **Ambiguity:** The access rule reads as if `@bytes[1]` authorizes only byte 1, so a two-byte target would add read permission over byte 2. But no page says whether element-borrow syntax followed by a recast names the source element alone, or the window the target needs from that element onward. Writing the window explicitly is not available as a workaround either: `@bytes[1..3]` over an owned mutable local array is refused today ("range of a collection that is not a shared view").
- **Options:**
  1. **The recast borrows the window (recommended):** `@a[i] as @T` borrows bytes `i` to `i + size_of(T)` of `a`. The checker proves that the window fits inside `a`, and that `i` is aligned when `T` needs alignment. The loan covers the whole window, so a write to any byte in it conflicts. The source access is then the window, so the access rule holds unchanged. The test that refuses `stat_buf[0]` flips to accepting it when the record fits. The 18 programs are accepted as written, and the probe still needs its alignment proof.
  2. **Write the window explicitly:** `@a[i] as @T` stays refused, but with a user-facing diagnostic instead of an internal error. Authors write `@a[i..i + 2] as @Pair`, and the checker gains ranges over owned arrays. The family and the probe are rewritten to that form.
  3. **Element recasts only to same-size targets:** a single element may be recast only to a type of the element's own size, and wider views must start from a whole array or slice borrow (`@a as @[u8]` first).
- **Status:** Raised from the `reference_recast_backing_footprint` sample failures and the `descriptor_walk` probe (2026-12-04); awaiting Zac + Jarod ruling.
