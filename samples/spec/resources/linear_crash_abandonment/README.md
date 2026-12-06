# Linear tickets on return and crash

The ticket has no automatic disposition. In `valid`, the normal branch consumes
the ticket in `release`. In `invalid`, the same branch returns while it still
holds the ticket. The compiler must diagnose that unconsumed value.

In `crash_with_live_ticket`, the callee still holds the ticket when it crashes.
The native executable traps and Psi reports `Trap`.

[Ownership](../../../../wiki/spec/language/ownership.md#paths-and-control-flow) · [Termination](../../../../wiki/spec/language/termination.md)
