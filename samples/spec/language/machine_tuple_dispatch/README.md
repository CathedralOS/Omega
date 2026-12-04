# Machine tuple dispatch

A complete machine-valued static tuple supplied through generic dispatch is
those selected declarations. The call records that result, and the caller
reads the record.

The requirement is admission of a
complete machine-valued static callable tuple through generic dispatch.
`pair<left, right>` supplies both machine arguments. `apply` selects that
tuple as `Observe` and calls it. `left` returns `kept` and `right` returns
`true`, so the true input takes `B(kept)` and yields true. `hold` requires
`direct == true`. The false arm of `pair` returns false, and `hold`'s false
arm crashes.

Before admission, a nested machine application whose static tuple contained a
machine operand was not a completely admitted callable tuple.

A callback's result reaches a wrapper's caller only through an authored
[callback result relation](../../../../../wiki/spec/language/effects.md#callback-result-relations),
so each machine states what it returns. `left` ensures `result == kept` and
`right` ensures `result == true`. `apply` ensures `Observe::ensures(kept, result)`.
`pair` ensures the guarded alternative its branch produces:
`(A::ensures(kept, true) && B::ensures(kept, result)) || (A::ensures(kept, false) && result == false)`.

Each twin changes only `left`, which returns `false` and ensures `result == false`.

| Place | Positive | Reject twin |
| --- | --- | --- |
| local | [local](local/main.omg) | [invalid](invalid_local/main.omg) |
| field | [field](field/main.omg) | [invalid](invalid_field/main.omg) |
| parameter | [parameter](parameter/main.omg) | [invalid](invalid_parameter/main.omg) |
| call result | [call result](call_result/main.omg) | [invalid](invalid_call_result/main.omg) |
| match join | [match join](match_join/main.omg) | [invalid](invalid_match_join/main.omg) |
| const name | [const name](const_name/main.omg) | [invalid](invalid_const_name/main.omg) |
| nested machine | [other state](other_state/main.omg) | [invalid](invalid_other_state/main.omg) |
| another machine | [other machine](other_machine/main.omg) | [invalid](invalid_other_machine/main.omg) |
| target body | [target body](target_body/main.omg) | [invalid](invalid_target_body/main.omg) |

Parameter and another-machine transports require `kept == true` so the true
subject arrives. They do not re-establish the tuple result after the call.
Reject fragments are `direct == true` and `hold`. An incomplete tuple
`pair<left>` still refuses specialization.

On Linux x86_64, all nine positives report native exit 0 and interpreter exit 0
from the native/Psi comparison. All nine twins reject. Windows, macOS, and QEMU were
not run.

- **Establishment:** `left` returns the subject and `right` returns true, and
  each ensures it. The tuple does not establish itself.
- **Identity:** the two selected machines are `left` and `right`, in that
  order, under the one subject.
- **Composition:** `apply` calls the selected tuple and forwards its result
  relation. `hold` reads the result.
- **Soundness:** a `left` that returns `false` leaves `true` unable to satisfy `hold`.
- **Psi 06–08 through Omega 07–09:** the nine positives agree on this host.
  The other hosted targets are bound and not executed here.

## Build-owned target-body migration

The `target_body` place and its twin carry no source target prefix.
Build-owned target selection replaces the prefixed family with ordinary named
implementations (`X86...` and `Arm...`) of a boundary-trait requirement, selected
by explicit target-keyed Build rows. The operation, inputs, contracts and exit
oracle are unchanged. The entry wrapper and each implementation check a tag
(17 for x86-64, 29 for AArch64), so a wrong Build row traps. Observed evidence is
Linux x86-64 native and Terminal Psi agreement for the positive and source
rejection for the twin; the other hosted targets keep their authored rows,
unexecuted here.
