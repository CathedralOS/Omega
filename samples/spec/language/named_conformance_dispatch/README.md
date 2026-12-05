# Named conformance dispatch

Owning task: **NAMED-IMPLEMENTATION-CONFORMANCE-MIGRATION** in
[TASKS.md](../../../../../TASKS.md). The requirement is that a named
implementation's inline member preserves its public ensures through generic
dispatch.

**Fact: Selected satisfies Arithmetic<i32> and inline combine preserves result == left + right.**

`Selected` is code, not a data subject. `apply` takes the typed static parameter
`const Operations: Arithmetic<i32>` and calls `Operations::combine(left, right)`.
Specialization substitutes `Selected`. The caller's ensures is the member's
public ensures after that substitution. Both operands stay in `0..=50`, and
the runtime oracle is `20 + 22 = 42`.

## Canonical transport row

Every positive below, including the root, declares `Expected exit: 0` and binds
`ProgramEntry` for `linux_x86_64`, `linux_arm64`, `macos_arm64`, `macos_x86_64`,
`windows_x86_64`, and `windows_arm64`.

| Place | Positive | Reject twin |
| --- | --- | --- |
| Root | [main](main.omg) | — |
| Local | [main](local/main.omg) | [invalid](invalid_local/main.omg) |
| Field | [main](field/main.omg) | [invalid](invalid_field/main.omg) |
| Parameter | [main](parameter/main.omg) | [invalid](invalid_parameter/main.omg) |
| Call result | [main](call_result/main.omg) | [invalid](invalid_call_result/main.omg) |
| Match join | [main](match_join/main.omg) | [invalid](invalid_match_join/main.omg) |
| Const name | [main](const_name/main.omg) | [invalid](invalid_const_name/main.omg) |
| Nested machine | [main](other_state/main.omg) | [invalid](invalid_other_state/main.omg) |
| Another machine | [main](other_machine/main.omg) | [invalid](invalid_other_machine/main.omg) |
| Another target body | [main](target_body/main.omg) | [invalid](invalid_target_body/main.omg) |

The native/Psi comparison reports Terminal Psi and native exit 0.
Eight twins lack the proof that the right operand is in `0..=50`.
The nested-machine twin needs that proof at `step`. The others need it at
`apply`. The ninth twin, `invalid_const_name`, sets `CEILING` to 100, so
its bounds allow either operand to exceed the maximum of 50 required by `apply`.

## Requirements and evidence

1. **Establishment.** `Selected`'s inline `combine` establishes
   `result == left + right` under the trait's requires. `apply` returns that
   call, so its ensures is the published member contract after evidence
   substitution, not a caller equality guard after the call.
2. **Identity and lifetime.** The operands are the same `i32` values at the
   dispatch: locals, record fields, parameters, call results, match arms, a
   const ceiling, a successor state, a forwarding machine, or a target body.
   No write sits between the bound and the call.
3. **Composition.** Every place copies the same sentence and consumes
   `result == left + right` from the dispatched call. The invalid twins supply
   insufficient bounds to prove the receiving machine's preconditions.
4. **Soundness boundaries.** A specialized body keeps the public requirement
   contract. The selected member body does not replace that contract. An
   ensures of `result == left + right + 1` still refuses. A missing operand
   bound still refuses.
5. **Checked-to-Terminal Psi lowering (Psi 06–08).** The evidence dispatch
   lowers to the selected inline member. Proof obligations are checked and
   erased. The native/Psi comparison agrees on exit 0 for the root and all nine places.
6. **Provider settlement, layout geometry, and ABI calling plans (Omega 00–02).**
   Each positive binds `ProgramEntry` for all six hosted targets. The `i32`
   operands and result use the ordinary integer calling plan.
7. **Instruction selection, register homes, and activation frame realization
   (Omega 03–06).** Native execution of the addition uses the host ISA integer
   add and the ordinary frame for `main`.
8. **Form encoding, branch relaxation, relocations, and native image emission
   (Omega 07–09 + emission).** All 10 positives pass native/Psi exit 0 on Linux
   x86-64, all 9 invalid twins reject at source checking, and root plus
   `target_body` emit native executables for all six hosted targets.

Matching-host execution covers Linux x86-64 (19/19 pass), macOS x86-64
(19/19 pass), macOS ARM64 (19/19 pass), and earlier Windows x86-64 runs;
Windows ARM64 still awaits matching-host execution. On Linux ARM64 at
`8092652409479e8fc4217c9e316ce2eb31f7abc6`, the maintained root and
`local` programs exited 0 natively and returned unit in Psi. The checker
refused `invalid_local` at the required bounds on the right operand of `apply`.

## Run record

Fresh (`macos_arm64`, `Darwin arm64`, based on `6422f866eee` with the
rigid-carrier trait-schema fix): `mbx xtask sample-gate --filter
samples/cli/facts/core/named_conformance_dispatch` completed 19/19 on
`macos_arm64` (full gate). The root and all nine positive places (`local`,
`field`, `parameter`, `call_result`, `match_join`, `const_name`, `other_state`,
`other_machine`, and `target_body`) passed with native wait status 0 and Psi
unit return (native/Psi agreement), and all nine `invalid_*` twins rejected
with their pinned diagnostic fragments. `linux_x86_64`, `linux_arm64`,
`macos_x86_64`, `windows_x86_64`, and `windows_arm64` were not run here.

Fresh (`macos_x86_64`, `Darwin x86_64`): `mbx xtask sample-gate --filter
samples/cli/facts/core/named_conformance_dispatch` completed 19/19 on
`macos_x86_64`. The root and all nine positive places (`local`, `field`,
`parameter`, `call_result`, `match_join`, `const_name`, `other_state`,
`other_machine`, and `target_body`) pass with native wait status 0 and Psi unit
return (native/Psi agreement), and all nine `invalid_*` twins reject. Direct
Psi execution of `invalid_local/build.omg` refuses `cannot prove requires
contract for call apply from probe: 0 <= right && right <= 50` (exit 200), and
`invalid_other_state/build.omg` refuses `cannot prove requires contract for
call step from probe: 0 <= b && b <= 50` (exit 200). `linux_x86_64`,
`linux_arm64`, `macos_arm64`, `windows_x86_64`, and `windows_arm64` were not
run here.

The check-tier ensures regression stamped `@5f668826adf3` is repaired on main
by reading the caller's public requirement contract in
`selected_call_site_contract`. This row does not add a second lookup.

Fresh: Windows x86-64, producer at the parent of this record.
The native/Psi comparison on the root and all nine places returns native exit 0 and
Terminal Psi exit 0. The nine reject twins still refuse
`cannot prove requires contract for call apply`. A caller ensures of
`result == left + right + 1` still refuses.

Retained: producer `7fc0404c1bcc`, target `macos_arm64`, recorded native and
Terminal exit 0 for the root and nine places before that check-tier regression.
That host was not re-executed here.

Remaining on **NAMED-IMPLEMENTATION-CONFORMANCE-MIGRATION**: const-expression
closure and package projection outside the qualified scalar inline path;
calling-policy and member kinds beyond the closed inline path; product-producer
parity for evidence binders; other hosts for this row and the earlier binder,
open-const, and calling-policy rows. `open_record_const_implementation` is a
separate witness.

## Build-owned target-body migration

The `target_body` place and its twins carry no source target prefix. Build-owned target selection replaces the prefixed family with ordinary named implementations (`X86...` and `Arm...`) of a boundary-trait requirement, selected by explicit target-keyed Build rows. The operation, inputs, contracts and exit oracle are unchanged. The entry wrapper and each implementation check a tag (17 for x86-64, 29 for AArch64), so a wrong Build row traps. The generic `apply<const Operations: Arithmetic<i32>>` stays an ordinary machine that each implementation calls; the entries acknowledge the blocking `main`. Observed on macOS x86-64 with optimized producers for base 4f87c9e08b1 and for the #1378 head: the migrated positive exits 0 under the native/Psi comparison (native and Terminal Psi agree) and every twin and control in the place still rejects with its authored fragment. No compiler change was needed. The other hosted targets keep their authored rows, unexecuted here.
