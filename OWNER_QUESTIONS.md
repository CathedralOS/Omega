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

### 1. Does a data `requires` over an atomic field bound the value the atomic cell holds?

- **Customer:** Lock-free counters with a standing ceiling: a semaphore whose permit count never exceeds its capacity, a ring index that stays below the buffer length, a reference count with a maximum. Each wants a load to yield a bounded value (so `100 - observed` is Exact) and each store or read-modify-write to prove the bound, without a lock. The A–F facts families `atomic_bounded_fetch` and `atomic_bounded_resident` (38 programs) are written this way: `data Cell requires value <= 100 { value: AtomicU32; }`.
- **Contracts checked:** [concurrency, atomic operations](wiki/spec/language/concurrency.md#atomic-operations) (atomics are dedicated core types, not implicitly atomic integers; operation contracts own every atomic event), [access policies](wiki/spec/resources/access.md) (atomic resident lifecycles and matching rules), [data and literals, case constraints](wiki/spec/language/data_and_literals.md) (default-domain clauses over fields), and `source-rust/subsystems/compiler/source-to-psi/pipeline/05_prepared-typed-trees-to-lowered-program/src/read/bodies/atomics.rs` (an atomic cell is a record type in clause reading, so `value <= 100` has no scalar side and is refused as "anonymous integer literal without an expected type").
- **Ambiguity:** No page says what a predicate over an atomic field means. Read as a standing bound on the resident value, every atomic event on that cell (store, swap, fetch, compare-exchange) must prove the new value keeps it, and every load may assume it. That gives atomic operations a proof obligation the concurrency page does not list. Read as a predicate over the cell itself, `value <= 100` compares a non-scalar and is ill-typed. The checker currently refuses these programs as unsupported, so neither reading is enforced.
- **Options:**
  1. **A data predicate over an atomic field bounds its resident value (recommended):** each atomic event that writes the cell proves the written value satisfies the clause. A load, and the prior value a fetch or swap returns, carries it. Zero initialization must satisfy it like any other construction.
  2. **Bound the operand type instead:** reject predicates over atomic fields. A standing bound is spelled on the cell's value type, for example an atomic over `u32 in AtMost<100>`, and atomic operations take and return that qualified type.
  3. **Reject both:** atomics carry no standing bounds. Programs prove ranges from each observation's own contract.
- **Status:** Raised from the A–F facts shard (2026-12-03); awaiting Zac + Jarod ruling.

### 2. How does a machine rank a loop that lives inside its assembly block?

- **Customer:** Authors of checked assembly with a backward jump: a countdown, a byte-copy loop, a retry around a flag test. Termination is now the default on every machine, so the enclosing machine owes a ranking for the loop. The loop's counter is a register (`eax`, `w0`), which exists only inside the `asm` block. The A–F facts families `checked_asm_countdown`, `checked_asm_zero_branch` and `checked_asm_rank_decrease` (57 programs) are blocked on this.
- **Contracts checked:** [assembly, block contracts](wiki/spec/language/assembly.md) ("A loop backedge still owes the enclosing machine's ordinary ranked-decrease obligation when termination is required"), [termination, ranking](wiki/spec/language/termination.md#ranking) (`terminates by subject -> View`; the page never says what a subject may name), and stage 05 of the source compiler, which reads the header clause in the machine's ordinary value scope and refuses `terminates by eax -> Nat::Descending` with "this expression has no visible value declaration in its source scope". Stage 06 `control_flow/rankings.rs` refuses the unannotated loops with "contract termination promise over an unranked cycle".
- **Ambiguity:** The assembly page assigns the obligation to the enclosing machine but no page says how its `terminates by` clause can name a register. `checked_asm_rank_decrease` writes `machine main() terminates by eax -> Nat::Descending`, which puts a register name in a header whose scope has no registers and which other ISA providers of the same requirement cannot share. `checked_asm_countdown` and `checked_asm_zero_branch` write no clause at all; they predate termination by default.
- **Options:**
  1. **A machine's `terminates by` may name a register of its assembly block (recommended):** the subject is the register's value at each backedge, read as an unsigned natural of the register view's width. Each provider body writes its own clause (`eax` on x86, `w0` on AArch64). This matches the assembly page's sentence and the `checked_asm_rank_decrease` programs; the other two families gain one clause per provider.
  2. **The rank is written on the loop's `asm machine` label:** `asm machine loop requires eax > 0 terminates by eax -> |nat|::Nat::Descending`. Registers are in scope there, and the enclosing header stays free of ISA names. The `checked_asm_rank_decrease` programs would move their clause.
  3. **Assembly loops are never ranked:** a machine with an assembly backedge must write `terminates?`, and so must every requirement it implements and every caller that promises termination.
- **Status:** Raised from the A–F facts shard (2026-12-03); awaiting Zac + Jarod ruling.

### 3. Must a count/address `as` cast rest on a stated address model, or may the checker use the address width its route already has?

- **Customer:** Code that turns a number into an address or back: a kernel building a physical address from a page-table entry, a memory scanner converting a scanned address to a `u64` to print or store it, an allocator computing a region's end. [Cathedral](https://github.com/CathedralOS/Cathedral)'s physical-address conversions and Squalr's scan results both do this. The probes `samples/cli/probes/exact_address_conversion` and `samples/cli/probes/address_model_package` write `requires address::Bound == 18446744073709551616` on every machine that converts, including the program entry.
- **Contracts checked:** [counts and addresses, separate roles](wiki/spec/language/counts_and_addresses.md#separate-roles) ("No global width equality or ordering relates counts to addresses … Interpreting a count as address geometry requires an occurrence-specific fit proof"), [bounds and lowering](wiki/spec/language/counts_and_addresses.md#bounds-and-lowering) ("Exact narrowing requires positive evidence that the value fits"), [carrier casts](wiki/spec/language/domains.md#carrier-casts) ("exact widening, or narrowing with representability proved"), [integer certificates](wiki/spec/terminal-psi/integer_certificates.md) (`IntegerCarrierBound`: for an `address` value "accept `0 <= value` independently of target selection. Its mathematical form bounds `MathValue` by the exact retained carrier endpoints, including an address model's width"), and the checker's own contract test `a_clause_states_the_address_bound_as_a_mathematical_integer` ("true at the width the route gives `address`, false at any other").
- **Ambiguity:** The language page says equal widths relate nothing and each conversion needs its own fit proof. The certificate page lets a proof use the address carrier's exact endpoints. The lowered form gives `address` one 64-bit carrier and reads `address::Bound` as the literal `2^64`, so today the fit of `value as address` for a `u64` is true by the carrier alone and `requires address::Bound == 2^64` adds nothing a proof uses. No page says whether that premise is required before a conversion may rely on the address width. The earlier tree-form checker, since removed, required it: `requires value <= 4096 { value as address }` was refused and the same machine with the `address::Bound` premise was accepted.
- **Options:**
  1. **The route's address carrier is the fit evidence (implemented now):** a conversion is accepted when the value provably lies in the destination under the address carrier the compilation uses. `u64 as address` and `address as u64` need no premise on today's six 64-bit targets; `address as u32`, a signed source and a `u128` source still owe a proof. A program that converts without a premise is refused when compiled for a route with a narrower address, at the cast.
  2. **A conversion may use the address width only under a stated premise (recommended if portability across address models is a goal):** `address::Bound` is symbolic in proofs. `value as address` needs `embed(value) < address::Bound` from a premise such as `requires address::Bound == 2^64` or from an address witness, and the target binding discharges the entry's premise. This needs a symbolic bound in the proof vocabulary and Psi encoding, and every converting machine must state its model, as the two probes already do.
  3. **Counts and addresses never convert by `as`:** conversions go through named core machines with explicit contracts. The probes and the ports are rewritten.
- **Status:** Raised from the address-cast work (2026-12-04). The compiler implements option 1 because it follows from the carrier the lowered form already has and accepts no conversion that changes a value; option 2 would later refuse programs option 1 accepts. Awaiting Zac + Jarod ruling.

### 4. May a binding that holds a view be reassigned a view of a different input lifetime?

- **Customer:** Code that walks between borrowed inputs with one cursor: a parser that switches from a header buffer to a body buffer, a lookup that falls back from a primary table to a default table, a helper that picks the shorter of two slices and keeps reading through one name. The facts family `shared_byte_view_rebinding` (18 programs) is written this way: `machine replace(mutable selected: @[u8], replacement: @[u8]) -> u8 { selected = replacement; selected[0] }`, with each input carrying its own elided lifetime.
- **Contracts checked:** [lifetimes, returned views](wiki/spec/language/lifetimes.md#returned-views) (elided input lifetimes are separate candidates; "Matching lifetime spellings never authorize returning unrelated storage"), [lifetimes, carried-loan transport](wiki/spec/language/lifetimes.md#carried-loan-transport) ("Assignment evaluates the replacement while old loans stay active, ends the overwritten field's carried loans, and installs the replacement's loans"), [state contracts, contract inputs and working values](wiki/spec/language/state_contracts.md#contract-inputs-and-working-values) (a `mutable` parameter is a working binding), and stage 05 `read/storage/regions/regions.rs` `agrees` ("An annotated local with an elided lifetime thus retains its initializer's region"), which refuses with "nothing relates two lifetimes of one machine".
- **Ambiguity:** The transport rule says what loans an assignment ends and installs, but no page says what lifetime a binding's type has once it can hold views of two unrelated input lifetimes. The compiler fixes a local's or a working binding's lifetime at its first value, so the second assignment names "another lifetime of the machine" and is refused. Both inputs outlive the body, so reading through either is sound; the open point is only what the binding may then be returned or stored as.
- **Options:**
  1. **A body binding's elided lifetime is the common part of what it holds (recommended):** a `mutable` local or working binding whose lifetime is not written takes every input lifetime assigned to it. It may be read, passed and reborrowed inside the body, but it cannot be returned or stored under any one of those lifetimes unless all its assignments carry that lifetime. The 18 programs are accepted as written.
  2. **Keep one lifetime per binding:** a binding's lifetime is fixed by its first value, as now. Programs that switch inputs declare one shared binder (`replace<'a>(mutable selected: @'a [u8], replacement: @'a [u8])`), which also makes callers supply both views at one lifetime. The 18 programs gain that binder.
- **Status:** Raised from the `shared_byte_view_rebinding` sample failures (2026-12-04); awaiting Zac + Jarod ruling.

<a id="atomic-publication-sequences"></a>

### 5. When a third participant advances an atomic flag, does the flag still publish the original payload?

A producer fills a queue slot, then publishes its ready flag. A helper advances the flag to show that it claimed the slot. Can a consumer that sees the helper's change rely on the payload the producer wrote?

Use two atomic words, both initially zero, so every read has a defined value. The producer stores `42` to `payload` with `NoOrdering`, then stores `1` to `flag` with `Publish`. The helper operates on `flag`. The consumer loads `flag` with `Receive`, sees the `2` written by the helper, then loads `payload` with `NoOrdering`.

| Helper operation | Proposed guarantee for the consumer |
| --- | --- |
| A successful `NoOrdering` read-modify-write reads the producer's `1` and writes `2`. | The consumer must see `42`. The operation continues the producer's publication. |
| A separate `NoOrdering` store writes `2` after `1` in the flag's modification order. | The consumer may still see `0`. The store supplies no observation linking the helper to the producer. |

**Recommend** adopting the release-sequence rule for a chain of successful, consecutive read-modify-writes on the same atomic. Each reads its predecessor's write. A separate store breaks the chain. This lets a helper advance a ready flag without acquiring the payload for its own use. The alternative is to recognize only a direct observation of a publication. Under that rule, the helper can use `ReceivePublish` to receive the producer's payload and publish it onward.

The spec defines a matching publication and a direct fence-to-fence observation, but leaves the intervening read-modify-write case open. The existing x86-64 and AArch64 encoders can emit instructions stronger than the source ordering requires. Observing `42` on those targets cannot settle which executions the language permits. [Ordering and fences](wiki/spec/language/concurrency.md#orderings) · [x86-64 atomic encoding](source-rust/subsystems/compiler/psi-to-native/targets/isa-x86_64/src/selected_form_encoding/system/atomic.rs) · [AArch64 atomic encoding](source-rust/subsystems/compiler/psi-to-native/targets/isa-aarch64/src/selected_form_encoding/operations/atomic.rs)

Awaiting owner ruling for `ATOMIC-PUBLICATION-SEQUENCES`.
