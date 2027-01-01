# Provider and installation verification

The `provider_admission` package verifies borrowed projections of native admission evidence. Wave 4 owns the calls from the driver and pipeline. Until those calls land, the package tests exercise these checks independently.

## Inputs and trust boundary

Keep checked declarations, evaluated Build facts, selected plans and measured outputs independent. Intern complete identities in one arena before comparing handles. Reserve zero for absent identities, with zero-based indices for positions. Never truncate a digest to form an identity. Keep the producer's full digest in the interner. Numeric report identities alone cannot establish equality of plans.

The package does not decode Psi or issue authority. The producer must supply a verified artifact, resolve typed operations through the target catalog, reconstruct receipt commitments from the original evaluation, and derive the component inventory and canonical bytes from the checked subject. Passing a claimant's copy as both inputs defeats these comparisons. Reject decoding, interning, classification or reconstruction failures before publication.

## Rust oracle and Omega checks

| Rust area | Omega entry points | Evidence to supply |
| --- | --- | --- |
| `behavior-exclusions` | [Semantic scope](behavior_closure.omg) and [saved receipts](correspondence_and_exclusions.omg) | Reachable unoptimized contexts in discovery order, selected roots, complete operation ranges, component policy, physical classes and the reconstructed receipt. Crash tags are Trap 1 and Abort 2. Physical tags are 0 through 15. |
| `provider-admission` | [Provider admission](provider_admission.omg), [authority](authority_review.omg), [host operations](host_authority.omg), [activation](task_activation.omg) | Reached requirements and bindings in boundary order, sorted unique review keys, exact receipt references, selected and original arguments, successful acquisition paths, and canonical suspension ranges. |
| `installation-admission` | [Guards and RAM](installation_admission.omg), [fatal arrivals](arrival.omg) | Surviving placements ordered by machine, operation and placement, corresponding measurements, resolved RAM owners, and the physical delivery root. For fatal installations provide gate order, inverse placement indices and one scratch word per stack domain including the interrupted stack. |
| `provider-correspondence` | [Candidate checks](correspondence_and_exclusions.omg), [grants](provider_grants.omg), [service reach](installation_reach.omg) | Checked and selected projections, owners sorted by grant key, publishers sorted by requirement and plan, dense dependency indices and service words. Use one zero word for an empty service vocabulary. |
| `component-description` | [Wire framing](component_wire.omg) and [inventory](component_description.omg) | Schema 4 artifact closure, canonical wire, embedded artifact and independent inventory in section, kind and identity order. The 64 MiB and 4,096-row limits are wire rules from Rust's `records.rs`. Normalize import and obligation keys to requirement identities, sealed outgoing references to provider keys, and provider occurrence references to full plan identities. |
| `native-bindings` | [Binding retention](component_and_bindings.omg) | Checked ABI telescope, target geometry, specialization, completion and result evidence, external issuer, evaluated receipt, closed callback binders and recomputed application. |
| `runtime-publication` | [Entry receipt](correspondence_and_exclusions.omg) and [host and component rosters](runtime_publication.omg) | Original entry and lowered execution scope, host provisions in boundary order, products in receiver and boundary order and every call edge in product and caller order. Caller zero denotes the root. Other callers use one-based indices. |

Run every applicable check before consuming its result. A successful header check alone cannot admit a component. Validate both its wire and its inventory. A successful issuer check alone cannot publish an image. Validate all host provisions and the entire component roster. Discard scratch results on refusal.

The service-reach and runtime checks use topological ranks supplied with the graph. Every dependency must decrease rank for service reach. Every runtime call must increase rank and every supplied product must have an incoming call. These local checks exclude cycles and disconnected products without allocating a second graph. Ordinary recursive program calls remain valid in the semantic scope.

## Focused proof

Run `omega run --tests source/subsystems/compiler/psi-to-code/verification/provider_admission/build.omg` from the workspace root. The [registered tests](provider_admission_test.omg) change individual evidence fields, include missing and duplicate rows, and check the refusal status or a false verdict.
