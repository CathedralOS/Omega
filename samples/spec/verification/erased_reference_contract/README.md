# Erased shared-reference contracts

A caller of `keep` must prove that both the integer it borrows and the record's
`value` field equal 7. The compiler checks those facts and omits the two
erased references from the executable call. The [root program](main.omg) uses
only those two arguments and returns Unit. See [explicit erased bindings](../../../../wiki/spec/proofs/contracts.md#explicit-erased-bindings)
and [the mathematical foundation](../../../../wiki/spec/proofs/foundation.md).

| How the references reach `keep` | Positive | Negative |
| --- | --- | --- |
| From a local integer and record | [Local](local/main.omg) | [Wrong record field](invalid_local/main.omg) |
| From a Build-selected implementation | [Selected body](target_body/main.omg) | [Wrong record field in the selected body](invalid_target_body/main.omg) |

The two positive programs call `keep` with an additional runtime argument.
They check that it returns 41 for one Boolean input and 42 for the other.
The negative programs keep the primitive referent at 7 and change the record
field to 8. The refusal must identify `record.value == 7` at the call.

The selected-body program also checks that Build chose the matching entry and
provider. The x86-64 implementation accepts tag 17 and the ARM64 implementation
accepts tag 29. The selected service permits a `Trap`, so the call belongs in
a machine that covers that outcome. See [crash coverage](../../../../wiki/spec/language/effects.md).

Run the maintained programs and their controls on the host with
`./target/release/xtask sample-gate --filter samples/spec/verification/erased_reference_contract`.
The other archived cases carry the same references through a field, parameter,
completed call, match, constant, nested machine, or separate machine. Their
sources remain in [the archived sample directory](https://github.com/CathedralOS/Omega/tree/270d993d/samples/cli/facts/core/erased_reference_contract).
