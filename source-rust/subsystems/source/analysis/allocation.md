# Repeated storage requests

`allocation.in_loop` records a request site on a cyclic Psi control path. Each site is reported once per enclosing component, even if multiple back edges can reach it. A conditional site can be skipped entirely. A termination rank proves progress and generally gives no exact iteration count.

## Evidence

* A Psi `EstablishActivationClaim` is an explicit request for activation-local storage. Its bound contributes to stack provisioning even on rejection. The committed byte count may be smaller. The [custody rules](../../../../wiki/spec/resources/activation_storage.md) prevent the claim from escaping the activation. A repeated site cannot have two live instances at once. The implementation may already reuse backing.
* For a direct machine call inside a cycle, the rule also identifies each such claim in the immediate callee. The call site identifies the repeated path and the callee name and operation identify the claim. The claim cannot outlive the call, even if it lies on a conditional path. Recursion and indirect calls are never expanded.
* Bundled bump allocation, bump-backed vector or container growth and virtual-memory requests are heuristics. The rule matches a checked declaration or specialization template by logical file, member, argument counts and structural result. A package could provide an identically shaped declaration. Growth takes bytes for vectors and four-byte slots for the bundled container. An arena can issue existing storage without an OS allocation.
* Plain locals, a push within capacity, growth supplied with replacement storage and arbitrary foreign calls provide insufficient evidence. Psi has no general heap allocation effect. The rule never infers an allocation from a bare function name.

The rule reads unsigned literal operands and direct literal arguments forwarded to a claim. It omits known zero-byte requests and claims known to exceed the bound. The default minimum of zero includes unknown sizes. A positive `--min-allocation` requires a known request of at least that many bytes. These are requested bytes before provider rounding or rejection.

## Lifetime evidence

| Tag | Evidence |
| --- | --- |
| Iteration | The attempt ends its block and the success arm releases before a further edge, claim, split or merge. Reverse release order identifies the claim. |
| Activation | The claim stays within its activation. Its release may occur outside this cycle. |
| Call | A directly called helper owns the claim until at most its return. |
| Carried | A possible exit edge passes the whole owned result out of the cycle. The rule follows straight-line initialization of fresh locals. A fallible request may still carry a failure outcome. |
| Unknown | Other returned storage may escape or need to remain live. No reuse inference is made. |

Before testing reuse, check live loans, suspension, observable addresses, zero initialization, failure behavior and provider release obligations. Repeated requests imply neither repeated physical allocation nor safe hoisting. The CLI fixtures under [allocation](../../../application/tests/fixtures/analyze/allocation) cover repeated versus outside requests, direct helper calls and a possible escape from the bundled bump allocator.

## Site visit bound

In a [checked natural ranking](../../../../wiki/spec/terminal-psi/control_flow.md#safety-and-progress), no internal edge increases rank and every complete cycle contains a strict decrease. A repeated visit to one block completes a cycle. With a single unsigned rank starting at most at `R`, a given block therefore admits at most `R + 1` visits, including a possible visit at zero. A path leaving a strongly connected component cannot re-enter it within the same machine invocation. The maximum over all entering edges consequently bounds each site separately. For a helper call, this bounds visits to the caller's operation. Its callee could request storage repeatedly on a separate internal cycle.

Every entry must supply a direct scalar rank parameter from an unsigned literal or a machine formal with a direct literal `<=` requirement. Missing limits, larger-than-representable bounds, signed and tuple ranks, unranked components and components containing machine entry all yield unknown. Decoding a standalone artifact does not establish the producer's checking judgment, so the CLI omits visit and lifetime inferences for those inputs.
