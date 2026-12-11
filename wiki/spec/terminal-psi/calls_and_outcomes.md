# Calls and outcomes

Indirect calls through [machine values](../language/machine_values.md) follow the same argument, result, proof, and custody rules as direct calls. [Package openings](../language/some_packages.md#opening-by-stable-subject) add exact witness and subject evidence, not another result kind or an implicit receiver. A returned borrow keeps its input-relative origin, and an opened witness cannot escape without a valid enclosing package.

Checking reconstructs call obligations and outcome guards under [fact validity](fact_validity.md). [Observations](observations.md) defines which outcomes an execution exposes, and [boundary realization](boundary_calls.md) owns provider selection and settlement.

## Normal results

A machine that can return normally declares one normal result form:

| Form | Semantic result |
| --- | --- |
| Unit | No runtime value, result `ValueId`, structural result place, or return-equality axiom. |
| Scalar | One typed value with a stable result pseudo-value. |
| Structural | An exact structural type, multiplicity, qualifications, and result place. |

Unit contracts may refer to parameters, never to an absent result. A Unit call is not a scalar call with a discarded result. `ReturnUnit` is a normal exit and charges one Terminal edge.

`ReturnStructural` moves a live source place and its ordered claim set to the declared result place. The verifier checks type, multiplicity, qualifications, claims, and content correspondence. Content-identity facts arise only at the validated return edge. Scalar and Unit machines cannot declare structural result places.

A structural call has its own operation-result place, with separate records for argument transfer and result claim binding. Each result claim names a path beneath the result place and continues the claim the callee's returning edge holds at that path instead of creating a new one; the caller names no callee claim identity. Different returning edges may hold different claims at the same path (two inputs swapped on two arms, or a fresh claim established on one), so a result's lineage can depend on which exit ran while its claim frontier stays fixed. The result and its claims enter the caller frontier only after normal completion; a callee crash creates no result.

ABI fragment width does not define whole-value identity. Source and result places stay distinct through lowering, assignment, emission, and installation. Qualifications and claims are semantic metadata, not extra ABI words.

Physical return, arrival, and disposal transport use the complete carrier layout without a byte-only qualification whitelist. Psi proves result membership; carrying a domain label does not mint a proof or disposal right. Byte-predicate evaluation separately requires owned or shared-readable byte storage and does not control whether other structural carriers keep domains.

### Scalar qualifications

A scalar declaration keeps both its payload carrier and its normalized qualification set (empty means bare). Matching payload carriers alone do not make signatures interchangeable: successor bindings, calls, and returns preserve the full qualification set. A call's qualified result becomes available only on normal completion.

Predicate-free, route-free scalar domain declarations live in the closed scalar qualification catalog, where canonical declarations, normalized sets, and qualification-change edges enter semantic identity. A change names the machine, edge, argument position, source value, and fresh destination parameter, comparing the exact domain applications on input and result:
- Strict addition gains memberships.
- Erasure drops memberships.
- Replacement drops and gains memberships in one step.

All three preserve the scalar payload and correspond to an authored [cast](../language/domains.md#domain-casts). Equal sets forward the value with no qualification change. An ordinary transfer, constant, load, or arithmetic operation cannot add membership on its own, and the input keeps its original qualification.

A replacement is one qualification-change edge with one completion per added domain on that argument. For `distance as -Km +Degrees`, the same value drops `Km` and must qualify for `Degrees`. Every removal must respect authority, ownership, and cleanup constraints that survive erasure; every addition needs its own predicate and issuer evidence on that incoming value. An erased membership grants no issuance right, and kept memberships need no new origin. Neither written entry order nor the destination's annotation proves a required predicate; the checker verifies every arrival independently.

Core arithmetic-policy operator implementations use these same qualification-change edges to establish their declared results. Their integer primitives yield bare values, including a composed saturating shift; a policy label on a primitive result cannot replace the implementation's establishment edge. The caller's operand types stay unchanged.

Predicate and routed scalar domains keep their declared theory in the same catalog. Establishment names a checked completion under the [retained origin rules](../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md): a predicate must be proved on every actual arrival, and an issuer route must match the checked callable or closed conformance. Neither a predicate-free tag cast nor a proved predicate grants issuer authority. Adding a child domain accounts for its ancestors on the same incoming argument under the [scalar completion rules](../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#scalar-completion-prerequisites). Short and explicit source spellings produce the same normalized obligations. Qualified scalar formals and results keep their predicates in entry and result contracts; missing predicates reject before those contracts can act as premises. Primitive storage and scalar fields keep the full qualified type as well, including through borrows and writes. Qualification adds no runtime tag, storage, or operation; the ordinary edge carries the payload. Host scalar arguments alone do not satisfy a qualified entry contract, so the interpreter must reject qualified host inputs that lack the required evidence.

### Structural qualifications

A structural root declares its type's whole-value domains and, as projected qualifications, every domain declared by fields beneath it (a field's domains belong to its owner's default domain). A place beneath a root has the memberships its root declares at that path. Call arguments and formals, call results and callee results, successor arguments and block parameters, normal returns, copies and moves, field initializers, and stores must each match the destination's memberships exactly; matching structural types alone are not enough.

`value as +Domain` and `value as -Domain` on a structural value are the only structural qualification changes. Each is a successor edge into a fresh block parameter named by one structural qualification-change row ([encoding](../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md)). A change strictly adds or strictly erases whole-value domains while keeping all projected memberships. Adding a domain with issuer routes names the enclosing callable's route, matched against its checked declaration just like a scalar issuer; a domain with predicates has no structural cast form and is refused. A domain governed by an access policy carries an empty issuer set: its values pass whole and nothing in the program creates it. Zero provisioning allows only domains with no predicates, routes, or prerequisites. A reference carries its referent's field memberships beneath `Referent`; its type cannot name whole-referent domains, so a reference to a qualified value has no form and is refused. Boundary formals follow the same rule, except that a host presenting a value only it issues (such as the Build lent to an evaluator) supplies the memberships the receiving formal declares. Qualified boundary results are refused. No other operation creates a qualified structural value. The lowered checker and artifact ingress share this single judgment, and membership adds no runtime tag, storage, or operation.

### Primitive array construction

`EstablishScalarArray { elements }` builds one complete owned structural value whose type is a fixed array recursively containing fixed arrays or a primitive scalar. Its operands are already evaluated scalar leaves in row-major order. Their count must equal the product of all dimensions, and each operand must dominate the operation and match the leaf carrier exactly. Construction performs no conversion, arithmetic, or floating-point rounding.

All dimensions remain in the structural type even when one is zero. An empty payload does not erase its element carrier or inner dimensions, and declarations below a zero dimension must still exist and be acyclic; an empty array cannot hide an unknown, recursive, or nonprimitive element shape.

The result is unrestricted, unqualified, and claim-free. Construction establishes no borrowed storage, content evidence, or qualification. Formation and operand-availability checks suffice for this total operation; it adds no proof obligation or special admission. Ordinary structural frontier and return rules still verify result availability and producer/consumer custody. It may appear anywhere among ordered operations, not only at a machine's return.

Execution keeps the typed leaf payload, not just an opaque place identity. One logical operation unit is charged before establishing the array; insufficient work establishes nothing. A later return charges its own edge. Suspension and calls preserve a completed array without replaying construction. Consumers that cannot pass the payload through arguments, results, transfers, or native code must reject that use explicitly; recognizing the structural type alone does not mean executable support.

### Complete record construction

`EstablishRecord { fields }` carries a complete field roster in declaration order, with earlier operations preserving authored operand evaluation order. Each scalar operand uses its exact integer, Boolean, or IEEE carrier, keeping payload bits intact with no conversion, rounding, or arithmetic. Bounded integers keep an independently checked range obligation, and nested fields transfer already completed whole owned records. See [structural access](structural_access.md#complete-record-construction) for child custody and the projected-owned construction limit.

Construction alone grants no nominal membership. Results keep Psi's checked membership judgments for that completed occurrence; the receiving annotation cannot supply them. Child memberships still come from the completed operands, not field declarations. A record adds no claim of its own: an affine result carries each owned member's claims rebased under that member's field, and a linear member keeps its identity through construction. Erased fields sit outside this operation. Affine results keep their cleanup and transfer obligations, while unrestricted payload availability is checked separately. Construction and every later read require their dominating producer. Each execution allocates independent storage. Owned unrestricted call arguments copy their nested payload; borrowed arguments keep the referent. Integer and Boolean field equations derive from the initializer values and expire on writes; IEEE bit preservation grants no mathematical equality.

## Call contracts

A call names its exact callee and positional actuals. Each published callee `requires` clause has one caller obligation at the same position. Validation checks the scalar and structural signature, defined operands, result, transfer rows, obligation arity and uniqueness, and surviving crash continuations. Structural qualifications do not occupy scalar proof slots.

The verifier substitutes actual values and places into requirements before importing guarantees. Clause positions and child order survive substitution even when actuals repeat or swap. Never reverse-match caller expressions or compare uninstantiated formal names. A callee's guarantees cannot prove its own invocation's requirements, and an argument's arithmetic obligations precede the call obligation.

Normal guarantees refer to the actual result and the right parameter versions. They hold only on normal return; external exit neither establishes them nor necessarily violates them. A no-normal-result terminal transfer publishes no result or normal-return guarantee. The reserved result refers to its contract owner, not to any local or parameter named `result`. Declared requirements and crash routes describe invocation entry; reassigned storage and earlier immutable snapshots are different values, so current reads cannot impersonate entry facts.

The verifier derives surviving crash routes from the pinned callee contract using the actual arguments. A simplified caller condition is proof information, not a replacement callee interface, and empty or untranslated continuation rows cannot erase a crash. A true route permits a crash without triggering one. An unconditional no-return callee crash needs no extra caller branch or fabricated crash event.

## Argument and result ordering

Operands evaluate in authored formal-position order, with nested producers finishing before the enclosing call. Mixed scalar and structural operands share this single order rather than forming two separate lists. Short-circuit control remains selective. A crashing operand stops later operands and the enclosing call from running.

Completed scalar operands and structural results keep their identities across evaluation and suspension. Private staging coordinates are not source binding ordinals. Source lowering must preserve the authored occurrence and exact producer/consumer link, even when substituting another same-typed value would pass Terminal type or ownership checks.

A completed bounded-byte result can supply a whole owned argument. Its carrier, live contents, live length, and declared byte predicates cross the handoff; equal capacity alone cannot replace the qualification contract. An anonymous unrestricted result needs no synthetic statement-local disposal. Mutable-receiver producers are still effectful calls evaluated once in authored order under ordinary loan checks; scheduling a producer proves neither its result predicates nor its receiver permissions.

A moved structural result needs no caller disposal because the receiver takes over transfer or cleanup. An unconsumed affine result requires caller cleanup, and multiple unconsumed results are disposed in reverse production order before older live parameters. Use before production, duplicate moves, forged producers, and cleanup of an already transferred result all reject.

A nested whole-result operand follows one of three transfer schedules:

| Use | Required ownership relation |
| --- | --- |
| Owned transfer | Transfers the temporary once to the enclosing call; no caller-return disposal. |
| Shared read | Keeps the owner live through the consumer, then disposes it on the normal continuation. |
| Partial transfer | Transfers the selected subtree and disposes its residual complement at the dying continuation. |

A shared read does not turn an owned result into a returned reference. Projected results require storage, loans, claim transfers, and residual cleanup; admitting a result signature alone proves none of these.

## Scalar evaluation and convergence

Scalar values and structural places use separate namespaces with full authored argument-position correspondence. Initializers run in source order and must dominate every use. Short-circuit expressions evaluate only selected operands. A convergence parameter names the chosen result; it does not authorize running both branches or changing structural ownership.

Every normal-return path performs its full required cleanup, whether lowering duplicates cleanup on leaves or shares a tail. Sharing must preserve result and referent identity, effects, proof premises, and cleanup order. Each preceding exact arithmetic operation must be justified on its own; a safe final result does not prove safe intermediates.

## Normal cleanup

[Ownership](ownership.md) defines claim paths, partial moves, residual complements, and nominal cleanup eligibility.

Each normal return or successor edge carries an ordered cleanup-action stream (empty when nothing needs disposal), distinguishing three kinds:

- Whole-root no-code disposal.
- Typed residual disposal.
- Executable nominal cleanup.

The verifier reconstructs the live frontier and reverse declaration order, checking every nominal target and obligation. Execution captures outgoing results or arguments before running cleanup. Only the selected edge's actions run, after its work charge succeeds, and destination bindings take effect after cleanup finishes. Nominal bodies run resumably: work exhaustion saves the action cursor and captured values without repeating effects or charging the edge again. Logical-work analysis composes their calls.

Lowering and publication preserve action order and call ownership. No-code disposal emits no target instructions. Register-held results alone are not persistent storage for a later projected use.

## External process exit

The canonical [process-exit requirement](../language/process_exit.md) has a closed external completion kind and no normal result. Calling it is a terminal transfer carrying the exact requirement and ordered arguments, with no normal successor, return postconditions, or implicit cleanup. Checking reconstructs its terminal-external observation.

An ordinary helper that exits conditionally keeps its normal continuation for the returning path. The verifier checks that path's result and cleanup without merging a fictional frontier from the exit branch. Reach ceilings propagate exit permission; they neither guarantee exit nor act as outcome guards.

Exit abandons the bound domain, including open linear obligations, with no disposal receipts. Local frontier evidence is only a lower bound; survivor guarantees require crossing evidence. Normal entry return must still settle or legally transfer task and resource custody under the root/runtime contract, even if physical exit uses an exit syscall.

## Suspension

Suspension is an interprocedural state of an ordinary call, not a Terminal CFG terminator. A call that may suspend has one local completion continuation. While parked:

- The operation is incomplete and its result does not exist yet.
- Later operations have not run.
- No return, crash, cleanup, or affine-disposal edge commits.

Parking transfers custody of the live activation to its owner: either a runtime or source code holding the activation's linear [execution claim](../build/task_runtime.md#owned-activations-and-typed-replies). The suspending call gets no continuation value. Resumption finishes the same incomplete call, establishes its result on normal return, and enters its continuation. Budget suspension likewise preserves completed work without repeating a paid call or transfer.

A [terminal machine call selected by a source transition arm](../language/state_contracts.md#terminal-calls-in-transition-arms) follows the same call lifecycle. On normal return it forwards the result through the enclosing machine's completion obligations (with no invented Unit result), and parking cannot commit completion early. Nested source machines follow the same lifecycle. Lowered block jumps are CFG transfers, not implicit task starts; turning a call into a jump must preserve that lifecycle, and tail-call lowering cannot drop live loan backing or cleanup duties.

Live loans include caller-originating and aggregate-carried loans needed by the incomplete callee, even with no later source use in the caller. Preserve parent lineage, access limits, and backing across the crossing under [loan preservation](../resources/suspension.md#borrows-across-suspension). The verifier must reject missing loan or claim preservation directly rather than relying on terminal source position or a generic safe-to-suspend flag.

A suspension site binds the call, checked crossing, callee, and commitment to the ordered live frontier. Its plan records each value and place, type, storage role, structural access, live claims, and loan links. Validation checks site/plan bijection, target, frontier commitment, membership, visibility and provenance, order, counts, and types, rejecting missing, duplicate, redirected, or understated rows.

Completeness requires an independently derived roster of possibly-suspending crossings. Matching a producer's site and plan is not enough: deleting both must not hide a required crossing. Scalar or block shape alone cannot prove liveness or claim custody.

The runtime activation plan maps the live frontier to selected storage, stack lease, and runtime provider, and target selection preserves that frontier.

`Task::request_cancel(@task)` adds no parked-state exit and keeps the external `Task<Result>` claim; it alters the eventual ordinary outcome at a checked safe point. `Task::finish(move task)` consumes the claim through its owned parameter. Crash remains a no-successor outcome.

Preserving a parked frontier proves safety, not finite response. Response analysis may report `NoFiniteGuarantee` at the responsible edge and its cyclic component; bounded-response and termination profiles reject that unless accepted finite-wait evidence closes it.

### Task activation identity

Build owns task-runtime `start` and `try_start` selection. Its strong, domain-separated specialization commitment binds the checked requirement and operation, package-qualified target and entry signature, parameter modes, and target machine contract. A compact specialization value is only a report coordinate. Runtime receipt invocation identity uses the strong commitment; compact equality cannot authorize another specialization. These selections ride in the [build-owned companion](product.md#build-owned-companion) without changing target-neutral call meaning.

## Crash

`Trap` and `Abort` are closed causes on distinct no-successor terminators. A crash is neither a normal transition nor a missing cleanup list.

Each site carries its canonical guard set, same-cause published route coverage, and a static local frontier lower bound. The guard keeps the incoming conjunction plus sound canonical consequences used as route witnesses; a derived consequence does not replace exact path identity.

Published buckets are fingerprinted and normalized by cause. Each holds a canonical disjunction of predicates over the same lowered values and places as executable Terminal Psi, with `Truth` for an unconditional clause.

The verifier proves every site guard from entry and CFG facts and checks same-cause coverage: either the published route is `Truth`, or the guard set contains a canonical predicate from that route. Call composition substitutes actual arguments and caller path facts; disproving every route removes that cause's edge from the caller's semantic frontier.

A callee-body fact is usable only when the body lies in the same fingerprinted verification unit; otherwise use the imported published ceiling and its proof evidence.

The frontier lower bound lists obligations definitely live at the site. It does not enumerate the dynamically abandoned frontier, certify unlisted state or external effects, or authorize survivors. Restart needs separate closed-custody, recovery, external-reset, and target-isolation evidence.

The interpreter returns a distinct crash outcome carrying the cause and semantic site, not normal result data. Build-time evaluation rejects a call with a surviving crash route, while a call that disproves every route stays admissible. Native lowering preserves reachable no-successor leaves. A physical check may stay even after a caller proves its semantic edge unreachable, unless valid specialization removes it.

Crash obligations are semantic and fingerprinted; their proof derivations are replaceable proof evidence material.
