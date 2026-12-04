# opaque_representation

First sample with an opaque representation pair: `boundary
data Token` (sibling `token.omg` via `use token;`) +
`TokenRepresentation satisfies
OpaqueRepresentation<Token, TokenBytes>` — the opaque
carrier travels as a machine param and carrier field while
its byte view stays an implementation choice.

## Learnings

- `use token;` exposes the sibling file's names
  unqualified in the importing file — `Token`, not
  `token::Token`.
- `boundary data Token [copy]` rejects in a package:
  "[copy] without an admitted property receipt" — the
  corpus fixture's `[copy]` claim rides hermetic
  provenance; a package must claim copy properties
  through the receipt route (unfiled, edge noted).

- A representation is inert until the build selects it
  (`wiki/spec/build/opaque_representations.md`): without
  `Build::select_representation<Token, TokenRepresentation>(builder)`
  the by-value `Token` parameter and field have no carrier, and native
  realization refused the state signature. The build now selects it.

No standard-library dependency and no `Main::exit`: the program has no
exit oracle, and `hits` records the reached arm. With the selection the
probe realizes natively on macOS arm64; a check target still needs no
selection, since only an actual by-value realization closes the demand.

A program cannot make an opaque value: `let token_value: Token;` is
refused with "opaque initialization requires boundary-supplied contents",
and so is a zero-initialized record that holds one. The probe gets both
tokens from the boundary trait `TokenIssuer`, whose `issue` the Build binds
to libc's `inet_makeaddr` on each hosted target (the Windows row names the
`omega_host.dll` shim that `opaque_closed_carrier_exchange` uses), and builds
`Main` from an issued token. `TokenBytes` is the one 32-bit word that call
returns. On linux_x86_64 the probe exits 0 natively and in Psi.
