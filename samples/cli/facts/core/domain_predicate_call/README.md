# Domain predicate call

A call inside a domain predicate is the declaration's body under the subject.
The predicate records that result, and the caller reads the record.

Owning task: **OPERATOR-MACHINE-SUPPLY**. The requirement is declaration-owned
call formation in domain and default predicates. `domain bool::Held requires
premise(self)` selects `premise`, whose body returns `kept`. Qualifying
`bool in Held` records that result. `hold(direct)` requires `direct == true`
and returns `direct`, so a value other than true takes `bad()` (`crash Trap`).

A data default-domain predicate uses the same declaration-owned call at
construction: `requires premise(self.kept)` admits `Mark { kept: true }` and
rejects `Mark { kept: false }` because the call evaluates false. That gate
already ran. This row is the scalar domain projection that lowering previously
dropped as unsupported qualification evidence.

Each twin changes only `premise`'s body from `kept` to `false`.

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
subject arrives. They do not re-establish `Held` after the qualification.
Each place adds the domain with `as +Held` and passes the value to `hold`'s
plain parameter with `as -Held`, as [named domain casts](../../../../../wiki/spec/language/domains.md#domain-casts)
require. The lowered-form checker reads `premise(self)` as `premise`'s body at
the cast operand (`read/clause_calls.rs`). Reject fragments are `bool::Held`
and `cannot prove the value of this cast is in the domain it adds`.

On Linux x86_64, after projecting the selected body into the scalar domain
predicate, all nine positives report native exit 0 and interpreter exit 0 from
the native/Psi comparison. All nine twins reject. Windows, macOS, and QEMU were not run.

- **Establishment:** `premise(self)` is the domain obligation. The body supplies
  the result; the annotation does not establish itself.
- **Identity:** the subject is one `bool` per place. The call's formal is that
  subject.
- **Composition:** `hold` reads the qualified value. No post-hoc guard replaces
  the domain call.
- **Soundness:** a body of `false` leaves `true` outside `bool::Held`.
- **Psi 06–08 through Omega 07–09:** the nine positives agree on this host.
  The other hosted targets are bound and not executed here.

## Build-owned target-body migration

The `target_body` place and its twin carry no source target prefix.
`BUILD-OWNED-TARGET-SELECTION` replaces the prefixed family with ordinary named
implementations (`X86...` and `Arm...`) of a boundary-trait requirement, selected
by explicit target-keyed Build rows. The operation, inputs, contracts and exit
oracle are unchanged. The entry wrapper and each implementation check a tag
(17 for x86-64, 29 for AArch64), so a wrong Build row traps. Observed evidence is
Linux x86-64 native and Terminal Psi agreement for the positive and source
rejection for the twin; the other hosted targets keep their authored rows,
unexecuted here.
