# Constructing the Omega bootstrap compiler

The [two cold routes](../../../bootstrap/README.md) use the same source and
package. This run used Linux x86-64 and commit
`a959d4734ceb61869f0cb5f2604f813064f0db64`. The two runs started together
on a shared four-CPU host. Wall times include the cold Gamma builds and
exclude building the route runner. Each invocation had a 7,200-second budget.
No stage cache was supplied. The Linux compiler used live pair storage.

The runner packed the Epsilon members and appended
[construct_omega.epsilon](../../../bootstrap/omega/construct_omega.epsilon).
The constructor received a 111-byte application request containing
`machine main() -> u8 { 42 }`. The native route completed in 117 seconds.
Its 47,322,276-byte constructor emitted a 22-byte Alpha program that exited 42.

The negative control changes bytes 98 and 99 of the request from `42` to
`zz`. The undeclared name preserves all frame lengths. The native constructor
returned the nine bytes `00 01 00 00 00 1e 00 00 00` and no executable payload.
The process exited zero in both cases, so the result bytes matter.

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| `subject.epsilon` | 2871416 | `194fa3538afaac14c9484178e0fff5c82d5ac7b396827f961f8d4a2b0b87f443` |
| `stdin.bin` | 111 | `6b0e2c118f5ed4b9b68c21013e79724f89ddedf53e97764a4c72bce292c6d69e` |
| `subject.delta` | 17304036 | `7de6f035851df3dcc50c5aebc7d93595fd1e9e46549960a3647a09534af18abf` |
| `subject.gamma` | 33786746 | `7b71063e5bae67c0e7ec665755eccffc7d1d6f54c8d5f31ddeacb3747b50fc9c` |
| `subject.elf` | 47322276 | `972619dfe4376e5f54308d01f740a8ec6e37dde118d82d10f13785a7cc31dc72` |
| `guest.eeout` | 27 | `405b922ca60e8bc110ec662ee5aee0353bb3d4c2ca4a7fce5d8ade1bbdef23bd` |
| `omega-program.tape` | 22 | `25c789ed6ce473847a1dc82854aad7b59d3ff336d4ed73a64a56c540b5d78384` |
