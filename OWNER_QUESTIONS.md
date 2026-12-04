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

<a id="generic-machine-callback-instantiation"></a>

### 1. May a generic machine fill a non-generic callback binder by instantiating its static parameters from the binder's signature?

- **Customer:** A helper that takes one callback for buffers of a fixed length and is handed a general machine written for any length: a checksum over `[u8; N]` passed where `machine(value: @[u8; 16]) -> u64` is expected, or a codec stage selected per frame size. The facts family `named_const_callable_family` (18 programs) passes `measure<'borrow, const Length: u64>(value: @'borrow [u8; Length]) -> u64` to `apply<const Count: u64, const Callback: CountedCallback<Count>>`, where `data CountedCallback<const Count: u64> = machine(value: @[u8; Count]) -> u64`, written `apply::<FOUR, measure>(@four)`.
- **Contracts checked:** [generics, nested contracts and proof families](wiki/spec/language/generics.md#nested-contracts-and-proof-families) ("Parameters on the alias name are supplied when naming the type; parameters on the signature are supplied when calling the callback"; "Selected arguments must satisfy the full callable contract"), [generics, invocation-lifetime families](wiki/spec/language/generics.md#invocation-lifetime-families) (lifetime binders match by fresh instantiation; "Type-generic callable families similarly check every admitted type alternative. Consumers prove each demanded application fits the declared family rather than inferring an interface from current uses"), and stage 04 `passes/specialization/conformances/callable_binder.rs` `binder_shape`, which requires the callback and the binder to declare the same static parameters and refuses with "its static parameters do not match the binder's".
- **Ambiguity:** The pages say how a callable type's own signature parameters are supplied and that a selected argument must satisfy the full contract, but none says whether naming a generic machine without its static arguments, where the binder has none, instantiates it from the binder's parameter types (`Length := Count`) or is refused. The lifetime rule creates fresh binders for invocation lifetimes, which suggests matching by instantiation, while "rather than inferring an interface" suggests refusal.
- **Options:**
  1. **Instantiate from the binder (recommended):** when every static parameter of the supplied machine is fixed by matching its parameter and result types against the binder's closed signature, the argument names that instance (`measure::<Count>`), and the full contract is then checked as for any selected callable. A parameter the signature does not fix is still refused. The 18 programs are accepted as written.
  2. **Require the instance to be written:** the argument must name a non-generic callable, so the programs write `apply::<FOUR, measure::<FOUR>>(@four)`. The binder matcher stays as it is.
  3. **Require a generic binder:** the binder declares the parameter on its signature (`machine<const Length: u64>(value: @[u8; Length]) -> u64`) and `apply` supplies it at the call (`Callback::<Count>(value)`).
- **Status:** Raised from the `named_const_callable_family` sample failures (2026-12-04); awaiting Zac + Jarod ruling.

<a id="reference-recast-backing-footprint"></a>

### 2. Does a recast of one borrowed array element to a wider record borrow the bytes that record covers?

- **Customer:** Code that reads a fixed-layout record sitting at an offset inside a byte buffer, such as a packet header, a descriptor ring entry or a file-format record, by viewing the bytes in place instead of copying them. The facts family `reference_recast_backing_footprint` (18 programs) writes `let view: @Pair = @bytes[1] as @Pair;` over a live `[u8; 4]`, where `Pair` is two `u8` fields, and expects the view to cover bytes 1 and 2 and to block a write to `bytes[2]` while it lives. The probe `samples/cli/probes/descriptor_walk` writes `@main.buf[off] as @Desc` over a `[u8; 48]` buffer the same way.
- **Contracts checked:** [recasts, access authority and concurrent observation](wiki/spec/layouts/recasts.md#access-authority-and-concurrent-observation) ("Every storage operation enabled by the target view must be authorized by the source access and its established evidence. A recast cannot add read, write, or concurrent-mutation permission"), [recasts, shared and mutable views](wiki/spec/layouts/recasts.md#shared-and-mutable-views) ("A runtime byte offset needs proved alignment congruence before supporting multi-byte elements"), and the checker test `representation_views.rs` ("One borrowed byte does not grant access to its siblings"), which expects `@receiver.stat_buf[0] as @...` to be refused. Today stage 06 `storage/places/loans/formation.rs` refuses every such recast as an internal error, "reference formation changes its captured referent type".
- **Ambiguity:** The access rule reads as if `@bytes[1]` authorizes only byte 1, so a two-byte target would add read permission over byte 2. But no page says whether element-borrow syntax followed by a recast names the source element alone, or the window the target needs from that element onward. Writing the window explicitly is not available as a workaround either: `@bytes[1..3]` over an owned mutable local array is refused today ("range of a collection that is not a shared view").
- **Options:**
  1. **The recast borrows the window (recommended):** `@a[i] as @T` borrows bytes `i` to `i + size_of(T)` of `a`. The checker proves that the window fits inside `a`, and that `i` is aligned when `T` needs alignment. The loan covers the whole window, so a write to any byte in it conflicts. The source access is then the window, so the access rule holds unchanged. The test that refuses `stat_buf[0]` flips to accepting it when the record fits. The 18 programs are accepted as written, and the probe still needs its alignment proof.
  2. **Write the window explicitly:** `@a[i] as @T` stays refused, but with a user-facing diagnostic instead of an internal error. Authors write `@a[i..i + 2] as @Pair`, and the checker gains ranges over owned arrays. The family and the probe are rewritten to that form.
  3. **Element recasts only to same-size targets:** a single element may be recast only to a type of the element's own size, and wider views must start from a whole array or slice borrow (`@a as @[u8]` first).
- **Status:** Raised from the `reference_recast_backing_footprint` sample failures and the `descriptor_walk` probe (2026-12-04); awaiting Zac + Jarod ruling.

<a id="samples-missing-crash-ceiling"></a>

### 3. May four samples whose crashing machine omits `crashes? Trap` be corrected by adding the clause, or must the checker accept them as written?

- **Customer:** The sample corpus that release gate `representative programs` runs. Four programs fail with "call from … to … has an uncovered Trap crash route" because a machine that can crash declares no crash clause:
  - `checked_asm_fence_contracts/match_join`: `joined` calls `marked_ordered` and `SelectedOrdered::ordered`, which both write `crashes? Trap`. In `call_result`, the matching machine `produce` writes `crashes? Trap`.
  - `opaque_closed_carrier_exchange/independent_copy/other_state`: the nested state `arrived` enters `failed()` when the opaque `receive(first)` returns false. Every sibling place makes that transition in `main`, which writes `crashes? Trap`.
  - `target_layout_derived_constant/invalid_other_state`: `verify` enters `bad()` on a runtime comparison. Its positive twin `other_state` writes `verify(...) crashes? Trap`. Without the clause, the checker reports the crash route instead of the pinned rejection "constant checking: scalar range condition", so the twin differs from its positive in two inputs.
  - `probes/trapping_probe`: `exercise` performs a Trapping `i32` addition that always overflows. That trap is the feature under test, and the README expects the interpreter to report the crash.
- **Contracts checked:** [effects.md](wiki/spec/language/effects.md) ("Omission always means never suspends, never blocks, never crashes, and terminates"; "omitted means never suspends, never blocks, never crashes"), [guarded crashes](wiki/spec/language/effects.md#guarded-crashes) ("For every derived site guard `D`, same-cause published guards `C_i` must prove `D implies OR_i(C_i)`"; "Only a body in the same fingerprinted verification unit may supply a local summary"), [numeric_values.md, overflow policies](wiki/spec/language/numeric_values.md) (a Trapping operation is its own `Trap` site), and AGENTS.md "The sample loop" ("Do not make a test pass by changing the program"). Since #8668, the checker gives callers the route a nested state's body proves, and none of these four bodies can rule its crash out.
- **Ambiguity:** The spec settles the language question: each of these machines can crash and publishes no route, so the checker must refuse it. What is open is which side is wrong. AGENTS.md forbids changing a program to make it pass, but these programs contradict the spec they claim to exercise, and their sibling places already write the clause.
- **Options:**
  1. **Add the clause (recommended):** add `crashes? Trap` to `joined`, `arrived`, the negative twin's `verify` and `exercise`, matching the sibling places. The positives then pass, and the negative twin reaches its pinned constant error. The fact each sample tests does not change.
  2. **Infer a ceiling for these machines:** change effects.md so that an omitted clause on a private machine or nested state publishes the crash routes its body reaches. That reverses "Omission always means … never crashes" for those machines.
  3. **Retire the four programs:** remove them from the gate as defective, and keep their siblings as the coverage.
- **Status:** Raised from the row 40 sample failures after #8668 (2026-12-04); awaiting Zac + Jarod ruling. Evidence for option 1: with the clause added to `arrived`, `independent_copy/other_state` runs at native 0 and Psi unit on `linux_x86_64`, and its twin `invalid_other_state` still rejects with "consumed".

<a id="float-results-decide-comparisons"></a>

### 4. May the proof kernel decide an IEEE comparison from the value a float operation computes from constants?

- **Customer:** Programs that compute a float from constants and then branch on it, such as `let nan: f32 = 0.0f32 / 0.0f32;` followed by `nan == nan`, or that read an `i32` known to hold `1065353216` through an `@f32` view and compare the result with `0.0`. Three row 40 samples fail this way: `crash_entry_nan_equality/other_state`, `crash_entry_nan_equality/parameter` and `crash_entry_ieee_view/other_state`. The checker cannot prove `nan != nan` or `observed != 0.0`, so a crash route it should rule out stays live.
- **Contracts checked:** [numeric_values.md, meaning, comparisons and representation](wiki/spec/language/numeric_values.md) ("Under IEEE comparison, ordered comparisons on NaN are false, `==` is false, `!=` is true, and `-0.0` equals `+0.0`"), [mathematical_values.md, float equality and source identity](wiki/spec/terminal-psi/mathematical_values.md) (IEEE `==`, raw identity and `FloatMeaning` identity are three separate relations), [classicality.md](wiki/spec/proofs/classicality.md) (`FloatMeaningNormalization` "Adds no IEEE equality or raw-bit identity") and [kernel_metatheory.md](wiki/spec/proofs/kernel_metatheory.md) ("the four float rules"). The bundled library already states the link: `Float::equal` ensures `result == FloatSemantics::equal(Float::meaning32(left), Float::meaning32(right))`, and `Float::divide` ensures the meaning of its result.
- **Ambiguity:** An IEEE comparison depends only on the payload-erased meaning of its operands (NaN payloads never change a comparison, and signed zeros compare equal), so deciding it from closed meanings is sound. But the spec keeps meaning and comparison apart, lists exactly four float kernel rules, and gives the kernel no way to evaluate a comparison from meanings or to read a float out of integer bits. Either path adds to the trusted kernel, so it needs a ruling rather than an implementation choice.
- **Options:**
  1. **Add a fifth float rule (recommended):** the kernel decides `x op y` when checked meaning equations give both operands closed meanings, by evaluating `FloatSemantics::op` on them, as the library's comparison `ensures` already state. `FloatMeaningNormalization` also evaluates closed `divide`. A float read through an integer view gets its meaning from the held integer when that integer is a known constant. classicality.md and kernel_metatheory.md gain the rule.
  2. **Reason through the library contracts only:** keep the kernel as it is and have the checker cite the `Float::equal` family's `ensures` as ordinary call facts. This needs the comparison in a guard to be treated as a call to `Float::equal` rather than a built-in proposition, which changes how guards are lowered.
  3. **Leave these facts out:** state in numeric_values.md that the checker does not evaluate float operations on constants, and correct or retire the three samples.
- **Status:** Raised from the row 40 sample failures (2026-12-04); awaiting Zac + Jarod ruling.

<a id="written-requires-byte-view-sample"></a>

### 5. May `stored_exclusive_byte_view/other_state` write the byte its nested state relies on into that state's `requires`?

- **Customer:** The sample corpus that release gate `representative programs` runs. In `samples/cli/facts/core/stored_exclusive_byte_view/other_state`, the nested state `inspect` writes `requires windows[0].length == 1`, omits a crash clause, and enters `bad()` (which crashes) unless `windows[0][0] == 19`. The checker refuses it with "call from `inspect` to `bad` has an uncovered Trap crash route".
- **Contracts checked:** [state_contracts.md, private entry inference](wiki/spec/language/state_contracts.md#private-entry-inference) ("Any authored `requires` clause is complete, even on a private helper: inference never conjoins extra entry conditions to make the body pass"), [assembly.md](wiki/spec/language/assembly.md) ("written ones never silently gain conditions") and [effects.md](wiki/spec/language/effects.md) ("Omission always means no crash routes").
- **Ambiguity:** The spec settles the language question: `inspect` may only assume its written `requires`, which says nothing about the byte, and it may not crash, so the checker must refuse it. The sample's comment ("preserves … byte 19 through owned transport") shows the author expected the caller's fact to reach `inspect`. AGENTS.md forbids changing a program to make it pass.
- **Options:**
  1. **Write the fact (recommended):** change the clause to `requires windows[0].length == 1 && windows[0][0] == 19`. The caller then proves the byte at the transition, which is the transport the sample means to test, and the invalid twin stays rejected for its empty window.
  2. **Remove the written `requires`:** an omitted clause lets the checker infer both conditions from the caller.
  3. **Retire the program** as defective.
- **Status:** Raised from the row 40 sample failures (2026-12-04); awaiting Zac + Jarod ruling.
