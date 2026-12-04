# Bounded activation establishment

Owning requirement: bounded activation (`wiki/spec/resources/activation_storage.md`).
Contract: [activation storage](../../../../../wiki/spec/resources/activation_storage.md).

`main.omg` commits three bytes under bound eight, borrows them through
`ActivationClaim::bytes(@mutable live)`, writes and reads byte two as 37,
releases the claim, then requires `Rejected` for a request of nine. The claim
is established, borrowed and released inside one machine body, so the linear
claim never crosses a call. The over-bound arm releases any unexpected claim
before the exit oracle traps.

| Place | Positive | Reject twin | Obligation |
| --- | --- | --- | --- |
| root | [`main.omg`](main.omg) | - | Commit 3 under bound 8, byte write/read `37u8`, LIFO release, and `Rejected` for 9. |
| local | [`local/main.omg`](local/main.omg) | [`invalid_local/main.omg`](invalid_local/main.omg) | Local `ActivationClaim` binding `live` lends `bytes`; the twin reads `bytes.length` after `release(live)`. |

## Pinned fixtures

| Obligation class | How this fact row establishes it |
|---|---|
| **Establishment** | `Activation::try_claim::<8>(3)` checks `committed <= bound` and establishes a caller-scoped linear claim whose `@mutable [u8]` view has runtime length 3. `try_claim::<8>(9)` returns `Rejected` without trapping or clamping. |
| **Identity and lifetime** | The mutable byte loan from `bytes(@mutable live)` is tied to the owning claim `live`. Releasing the claim returns its bytes to activation storage, which changes storage under any live loan. |
| **Soundness boundary** | `invalid_local` uses `bytes` after `release(live)`. Source checking refuses it with `storage is changed while a conflicting reference remains live`. |
| **Lowering and execution** | The claim lowers to Terminal Psi `EstablishActivationClaim` and `ReleaseActivationClaim`. Native lowering reserves the bound in the frame and reborrows the claim's stored byte descriptor. Linux x86-64 native and Terminal Psi agree on exit 0; the other hosted targets keep their authored rows, unexecuted here. |

Perturbing the oracle (`observed == 37u8` to `observed == 36u8`) while the store
of 37 is kept makes both engines take `bad()` and trap.
