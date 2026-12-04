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

### 1. May a content-bearing qualification with no backing authority introduce its root content by an ordinary cast?

- **Customer:** Programs that prove conservation over purely numeric ranges with no storage or device behind them: a scheduler splitting a time window among tasks, a sharder splitting a key or hash range, an allocator planning sub-ranges before any memory exists. Each wants the `IntervalSet` / `CountedQuantity` algebra and the `separate`/`Identity` conservation proof, but has no provider or installed entry that issues the range. The A–F facts families `address_count_partition`, `borrowed_content_partition`, `content_interval_adjacency`, `content_reunion` and `finite_family_owned_field` (about 95 programs) are written this way: `main` forms the root with `Region { base: 10, length: 80 } as +Owned`.
- **Contracts checked:** [content custody](wiki/spec/resources/content_custody.md#source-conservation-contracts) ("Introductions and custody exits are independently authorized frontier rows, not freely authored algebra terms"), [authority, external roots and issuance](wiki/spec/resources/authority.md#external-roots-and-issuance) ("Fresh content has only two origins … constructors, result annotations, implementing a requirement, and calling it ordinarily cannot mint new capacity"), [program-local content roots](wiki/spec/resources/storage.md#program-local-content-roots), `source/library/core/extent.omg` (`Granted` is established only through boundary requirements), and `source-rust/subsystems/compiler/psi/semantics/src/structural/structural_qualifications/machine_validation.rs` (a content-bearing cast must be a proved transfer, and an issuer route cannot introduce content either).
- **Ambiguity:** The issuance rules are written for authority over backing: provider issuance needs supply and custody evidence, and installed roots need finite capacity. They do not say whether a qualification whose projection denotes no backing (the families' comment: "this local carrier grants no storage rights") is still authority. If it is, a numeric range can never enter checked custody without inventing a boundary provider or an entry parameter, and the families must be rebuilt around one. If it is not, the spec needs a rule that separates proof-only content from authority-bearing content. The checker currently refuses these programs as a checker defect, with no verdict, so neither reading is enforced.
- **Options:**
  1. **Every content-bearing qualification is authority (recommended for safety):** keep the current rules. The checker rejects a root-forming cast with a verdict ("fresh content needs an authorized introduction"), and the families take their root from an admitted provider or an installed entry parameter.
  2. **Allow proof-only content roots:** a domain that declares no access policy and whose carrier holds no backing may introduce its projection by `as +D`. Its content is accounted for conservation but grants no storage rights and cannot be combined with authority-bearing content of the same coordinate space.
  3. **Add an explicit proof-only marker:** the same as option 2, but only for a domain declared with an explicit marker, so authority stays the default.
- **Status:** Raised from the A–F facts shard (2026-12-03); awaiting Zac + Jarod ruling.

### 2. Does a data `requires` over an atomic field bound the value the atomic cell holds?

- **Customer:** Lock-free counters with a standing ceiling: a semaphore whose permit count never exceeds its capacity, a ring index that stays below the buffer length, a reference count with a maximum. Each wants a load to yield a bounded value (so `100 - observed` is Exact) and each store or read-modify-write to prove the bound, without a lock. The A–F facts families `atomic_bounded_fetch` and `atomic_bounded_resident` (38 programs) are written this way: `data Cell requires value <= 100 { value: AtomicU32; }`.
- **Contracts checked:** [concurrency, atomic operations](wiki/spec/language/concurrency.md#atomic-operations) (atomics are dedicated core types, not implicitly atomic integers; operation contracts own every atomic event), [access policies](wiki/spec/resources/access.md) (atomic resident lifecycles and matching rules), [data and literals, case constraints](wiki/spec/language/data_and_literals.md) (default-domain clauses over fields), and `source-rust/subsystems/compiler/source-to-psi/pipeline/05_prepared-typed-trees-to-lowered-program/src/read/bodies/atomics.rs` (an atomic cell is a record type in clause reading, so `value <= 100` has no scalar side and is refused as "anonymous integer literal without an expected type").
- **Ambiguity:** No page says what a predicate over an atomic field means. Read as a standing bound on the resident value, every atomic event on that cell (store, swap, fetch, compare-exchange) must prove the new value keeps it, and every load may assume it. That gives atomic operations a proof obligation the concurrency page does not list. Read as a predicate over the cell itself, `value <= 100` compares a non-scalar and is ill-typed. The checker currently refuses these programs as unsupported, so neither reading is enforced.
- **Options:**
  1. **A data predicate over an atomic field bounds its resident value (recommended):** each atomic event that writes the cell proves the written value satisfies the clause. A load, and the prior value a fetch or swap returns, carries it. Zero initialization must satisfy it like any other construction.
  2. **Bound the operand type instead:** reject predicates over atomic fields. A standing bound is spelled on the cell's value type, for example an atomic over `u32 in AtMost<100>`, and atomic operations take and return that qualified type.
  3. **Reject both:** atomics carry no standing bounds. Programs prove ranges from each observation's own contract.
- **Status:** Raised from the A–F facts shard (2026-12-03); awaiting Zac + Jarod ruling.

### 3. How does a machine rank a loop that lives inside its assembly block?

- **Customer:** Authors of checked assembly with a backward jump: a countdown, a byte-copy loop, a retry around a flag test. Termination is now the default on every machine, so the enclosing machine owes a ranking for the loop. The loop's counter is a register (`eax`, `w0`), which exists only inside the `asm` block. The A–F facts families `checked_asm_countdown`, `checked_asm_zero_branch` and `checked_asm_rank_decrease` (57 programs) are blocked on this.
- **Contracts checked:** [assembly, block contracts](wiki/spec/language/assembly.md) ("A loop backedge still owes the enclosing machine's ordinary ranked-decrease obligation when termination is required"), [termination, ranking](wiki/spec/language/termination.md#ranking) (`terminates by subject -> View`; the page never says what a subject may name), and stage 05 of the source compiler, which reads the header clause in the machine's ordinary value scope and refuses `terminates by eax -> Nat::Descending` with "this expression has no visible value declaration in its source scope". Stage 06 `control_flow/rankings.rs` refuses the unannotated loops with "contract termination promise over an unranked cycle".
- **Ambiguity:** The assembly page assigns the obligation to the enclosing machine but no page says how its `terminates by` clause can name a register. `checked_asm_rank_decrease` writes `machine main() terminates by eax -> Nat::Descending`, which puts a register name in a header whose scope has no registers and which other ISA providers of the same requirement cannot share. `checked_asm_countdown` and `checked_asm_zero_branch` write no clause at all; they predate termination by default.
- **Options:**
  1. **A machine's `terminates by` may name a register of its assembly block (recommended):** the subject is the register's value at each backedge, read as an unsigned natural of the register view's width. Each provider body writes its own clause (`eax` on x86, `w0` on AArch64). This matches the assembly page's sentence and the `checked_asm_rank_decrease` programs; the other two families gain one clause per provider.
  2. **The rank is written on the loop's `asm machine` label:** `asm machine loop requires eax > 0 terminates by eax -> |nat|::Nat::Descending`. Registers are in scope there, and the enclosing header stays free of ISA names. The `checked_asm_rank_decrease` programs would move their clause.
  3. **Assembly loops are never ranked:** a machine with an assembly backedge must write `terminates?`, and so must every requirement it implements and every caller that promises termination.
- **Status:** Raised from the A–F facts shard (2026-12-03); awaiting Zac + Jarod ruling.

### 4. Do formula-less and evidence-carrying `proposition` declarations stay in the language?

- **Customer:** A package that must state something no formula over its inputs can define. One kind is a completed event: a driver wants `ready(port)` to mean "the device at this port finished its handshake", carried from the machine that performed it to the machines that require it, the way the bundled `|assembly_model|::port_written(port, byte)` records a completed `out`. The other kind is a proof token attached to one result case: `pick(gate)` returns `Outcome::Success` together with evidence of `above(gate.threshold)`, and the caller receives that evidence only in the `Success` arm. The probes `named_proposition_roster`, `plural_named_witnesses` and `proposition_surface`, one machine of `assembly_proposition_labels`, and the facts family `outcome_structural_evidence` (19 programs) are written this way.
- **Contracts checked:** [mathematical bindings, scope](wiki/spec/proofs/mathematical_bindings.md#scope) ("No `forall`, `exists`, `claim`, `proposition`, or `implies` syntax is added by this settlement. Dedicated formula declarations and proposition-returning machines remain optional, unaccepted naming proposals"), [named mathematical definitions](wiki/spec/proofs/mathematical_bindings.md#named-mathematical-definitions) (a `let` with a term body is the one form for predicates; it has no bodiless form), [witnesses, existence and proof construction](wiki/spec/proofs/mathematical_bindings.md#witnesses-existence-and-proof-construction) (a constrained record carries a witness; no declaration binds a proposition to an evidence trait), [contracts, machines and bundles](wiki/spec/proofs/contracts.md#machines-and-bundles) ("To carry mathematical evidence instead, declare an ordinary field of that evidence type or state a schema validity constraint"; the page has no rule for outcome-specific evidence, although the `outcome_structural_evidence` README cites it for one), [machines, nested machines](wiki/spec/language/machines.md) ("A named evidence output declared in a machine's `ensures` (such as `selected` in `ensures Outcome::Success -> { selected: … }`) is assigned only in that machine's own body"), [package review](wiki/spec/packages/review.md) ("transparent propositions and explicitly assigned proof evidence"), the [retirement inventory](wiki/drafts/audits/proposition_surface_retirement.md), and `source-rust/subsystems/compiler/source-to-psi/pipeline/05_prepared-typed-trees-to-lowered-program/src/read/clauses/contracts/reading.rs` (`named_proposition` reads a formula, serves the two compiler-known assembly effects, and refuses every other bodiless or `evidence` declaration).
- **Ambiguity:** The settlement excludes `proposition` declarations, and a formula is covered either way: `let bounded(value: i32): |proof|::Strict<0> = value >= 0 && value <= 10;` is specified and checked. Two forms have no specified replacement. `proposition ready(value: i32);` has no formula, so no `let` states it, and the bundled library itself declares three such predicates for assembly effects. `proposition above(limit: u32) evidence Evidence;` with named clauses (`requires first: first_ready()`, `ensures Outcome::Success -> { selected: above(gate.threshold); }`, `selected = Fresh;`) is described by one sentence of the machines page and one phrase of the review page, while no page defines what the evidence value is, who may construct it, or how a named clause binds it. The parser and typing accept both forms; the checker refuses them as unsupported, so neither reading is enforced.
- **Options:**
  1. **Retire both forms (recommended, the settlement as written):** the parser rejects a `proposition` without a formula and one with `evidence`. The assembly effects become compiler-known declarations of the core library with no authored spelling for other packages. A program that carries a fact names a formula with `let`, and one that carries evidence returns an ordinary constrained record or cites a theorem through a generic proof parameter. The sentence in the machines page and the phrase in the review page are deleted, and the listed probes and the facts family are rewritten on those forms.
  2. **Keep formula-less predicates only:** a bodiless declaration names an uninterpreted predicate. Only a contract that already holds it, or a compiler-known instruction effect, establishes it; nothing unfolds it. The evidence form and named clauses are retired as in option 1.
  3. **Keep both:** specify the evidence form too: which values inhabit an evidence trait, that a named `ensures` output must be assigned exactly once in the declaring body, and that a named `requires` binds the caller's evidence for forwarding.
- **Status:** Raised from the named-proposition probes (2026-12-04); awaiting Zac + Jarod ruling.

### 5. Can a Build name a dependency's own service in that dependency's reach ceiling without a second stage?

- **Customer:** An application that uses a library which declares its own boundary service: an address codec that calls libc through its `AddressParts` trait, a motor driver with a `MotorControl` trait, a telemetry package with `Sensor<17>`. The application must list that service in the library's `max_reach`, because the ceiling is empty by default and the library reaches its own service. The facts family `opaque_closed_carrier_exchange` is written this way: 40 independent-composition programs call `|producer|::AddressBridge::host`, whose provider reaches `|producer|::AddressParts`, from a single `build.omg` that registers `producer` with no ceiling. All 40 are refused with "dependency `producer` exceeds its reach ceiling".
- **Contracts checked:** [dependency reach](wiki/spec/packages/staged_inputs.md#dependency-reach) ("Every dependency use has a reach ceiling, defaulting to `max_reach: []`", "Custom services like `MotorControl` … are valid", "`Build::service::<S>(build)` reflects the concrete boundary application selected in the current Build scope"), [selecting product declarations without executing them](wiki/spec/build/scoped_execution.md#selecting-product-declarations-without-executing-them) ("a small set of toolchain ops take designated product operands", listing `bind`, `bind_native`, `select_provider` and test groups; "Only those declaration-reference operands resolve in the product context"), [packages available to the initial Build](wiki/spec/packages/staged_inputs.md#packages-available-to-the-initial-build) (Build code that itself uses a package needs a preparing stage), and `source-rust/subsystems/compiler/foundation/language-core/src/build/operations.rs` (the compiler also gives product operands to `select_representation`, `exclude_service` and `audit_service`, but not to `service`).
- **Ambiguity:** Read strictly, the scoped-execution page settles this: `Build::service` is not a designated op, so its operand resolves in the Build, and a Build that registers `producer` cannot also name `|producer|::AddressParts`. The compiler agrees and refuses it with "Build import `{producer}/main.omg as producer` has no supplied source". The audio samples follow that reading with a `build.omg` that registers the library and a `configure.omg` that states its ceiling. Two things stay open. The reach page shows `Build::service` beside `|dependency|::add` in one Build and never says that a ceiling naming the library's own service needs a second stage, while the designated list is already wider in the compiler than on the page (`exclude_service` and `audit_service` name the same kind of declaration). And the staged repair adds one `.omg` file to each of the 40 fact programs, which the frozen `samples/cli/facts/` set forbids.
- **Options:**
  1. **`Build::service` takes a designated product operand (recommended):** its operand resolves with the Product's sources, as a provider selection's operands do, so one Build registers a library and states a ceiling that names the library's own service. Naming a declaration runs none of the library's code, so no preparing stage is needed. The compiler must carry the service reference unresolved until the dependency's sources are admitted. The 40 programs then change two lines each.
  2. **Naming a dependency's service needs its binding in the Build (the pages as written):** keep today's reading and say so on the reach page. Every consumer of a library with its own service writes a preparing stage. The 40 fact programs each gain a `configure.omg`, which needs a stated exception to the frozen set.
  3. **A dependency's own services do not count against its ceiling:** the edge bounds only services declared outside the dependency. The 40 programs pass unchanged, but a consumer can no longer cap or see a library's own foreign-backed service through `max_reach`, and a full audit becomes the only place it shows.
- **Status:** Raised from the reach-ceiling sample failures (2026-12-04); awaiting Zac + Jarod ruling.

### 6. Must a count/address `as` cast rest on a stated address model, or may the checker use the address width its route already has?

- **Customer:** Code that turns a number into an address or back: a kernel building a physical address from a page-table entry, a memory scanner converting a scanned address to a `u64` to print or store it, an allocator computing a region's end. [Cathedral](https://github.com/CathedralOS/Cathedral)'s physical-address conversions and Squalr's scan results both do this. The probes `samples/cli/probes/exact_address_conversion` and `samples/cli/probes/address_model_package` write `requires address::Bound == 18446744073709551616` on every machine that converts, including the program entry.
- **Contracts checked:** [counts and addresses, separate roles](wiki/spec/language/counts_and_addresses.md#separate-roles) ("No global width equality or ordering relates counts to addresses … Interpreting a count as address geometry requires an occurrence-specific fit proof"), [bounds and lowering](wiki/spec/language/counts_and_addresses.md#bounds-and-lowering) ("Exact narrowing requires positive evidence that the value fits"), [carrier casts](wiki/spec/language/domains.md#carrier-casts) ("exact widening, or narrowing with representability proved"), [integer certificates](wiki/spec/terminal-psi/integer_certificates.md) (`IntegerCarrierBound`: for an `address` value "accept `0 <= value` independently of target selection. Its mathematical form bounds `MathValue` by the exact retained carrier endpoints, including an address model's width"), and the checker's own contract test `a_clause_states_the_address_bound_as_a_mathematical_integer` ("true at the width the route gives `address`, false at any other").
- **Ambiguity:** The language page says equal widths relate nothing and each conversion needs its own fit proof. The certificate page lets a proof use the address carrier's exact endpoints. The lowered form gives `address` one 64-bit carrier and reads `address::Bound` as the literal `2^64`, so today the fit of `value as address` for a `u64` is true by the carrier alone and `requires address::Bound == 2^64` adds nothing a proof uses. No page says whether that premise is required before a conversion may rely on the address width. The earlier tree-form checker, since removed, required it: `requires value <= 4096 { value as address }` was refused and the same machine with the `address::Bound` premise was accepted.
- **Options:**
  1. **The route's address carrier is the fit evidence (implemented now):** a conversion is accepted when the value provably lies in the destination under the address carrier the compilation uses. `u64 as address` and `address as u64` need no premise on today's six 64-bit targets; `address as u32`, a signed source and a `u128` source still owe a proof. A program that converts without a premise is refused when compiled for a route with a narrower address, at the cast.
  2. **A conversion may use the address width only under a stated premise (recommended if portability across address models is a goal):** `address::Bound` is symbolic in proofs. `value as address` needs `embed(value) < address::Bound` from a premise such as `requires address::Bound == 2^64` or from an address witness, and the target binding discharges the entry's premise. This needs a symbolic bound in the proof vocabulary and Psi encoding, and every converting machine must state its model, as the two probes already do.
  3. **Counts and addresses never convert by `as`:** conversions go through named core machines with explicit contracts. The probes and the ports are rewritten.
- **Status:** Raised from the address-cast work (2026-12-04). The compiler implements option 1 because it follows from the carrier the lowered form already has and accepts no conversion that changes a value; option 2 would later refuse programs option 1 accepts. Awaiting Zac + Jarod ruling.
