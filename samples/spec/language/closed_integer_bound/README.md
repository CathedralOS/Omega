# Closed numeral order establishes an executing bound

Each program assigns 3 to a value in `Small`, whose bounds are 0 through 5.
The assignment explicitly adds the domain with `as +Small`. The subtraction
removes it with `as -Small` and uses the established bound to prove that
`5u64 - value` fits. The program checks that the result is 2.

Each invalid program changes the assignment input to 6, directly or through
the named constant in `const_name`. The checker rejects the cast because 6 is
outside `Small`.

The missing implementation was inside bounded denotation: a primitive closed
order was installed as an assumption of its conclusion, even though the existing
numeral-order producer could derive it from the fixed arithmetic laws. Primitive
leaves now share `closed_inhabitant` with predicate conversion. This introduces
no calculus rule, arithmetic axiom, or new source proof route. Unsupported
closed values retain their explicit decision fallback.

| Place | Positive | Reject twin |
| --- | --- | --- |
| local | [local](local/main.omg) | [invalid](invalid_local/main.omg) |
| field | [field](field/main.omg) | [invalid](invalid_field/main.omg) |
| parameter | [parameter](parameter/main.omg) | [invalid](invalid_parameter/main.omg) |
| call_result | [call_result](call_result/main.omg) | [invalid](invalid_call_result/main.omg) |
| match_join | [match_join](match_join/main.omg) | [invalid](invalid_match_join/main.omg) |
| const_name | [const_name](const_name/main.omg) | [invalid](invalid_const_name/main.omg) |
| other_state | [other_state](other_state/main.omg) | [invalid](invalid_other_state/main.omg) |
| other_machine | [other_machine](other_machine/main.omg) | [invalid](invalid_other_machine/main.omg) |
| target_body | [target_body](target_body/main.omg) | [invalid](invalid_target_body/main.omg) |

All positives bind the four hosted targets. Execution evidence is Linux x86-64 only; foreign
native hosts are not claimed.

## Requirements established

- Establishment: an actual bounded assignment proof evidence proves the literal
  lies inside the complete domain; the goal is not installed as an assumption.
- Identity and lifetime: each immutable transported value retains the bound
  established by the completed assignment. No intervening write changes it.
- Composition: the bound reaches the subtraction through all nine places;
  the only equality guards check the final runtime oracle. Both join arms run.
- Soundness: the source false twin rejects; kernel regressions retain the exact
  fixed-law closure and reject missing numeral definitions, changed operands,
  and false comparisons. Fixed arithmetic laws remain explicit assumptions.
- Psi 06–08: the checked domain permits exact subtraction; proofs are erased
  and Terminal interpretation executes the authored scalar consumer.
- Omega 00–02: ordinary hosted entry binding, scalar layouts, field placement,
  and call/state argument plans carry the value.
- Omega 03–06: subtraction, scalar calls, field loads, joins and state transfers
  realize the same consuming operation.
- Omega 07–09: the Linux ELF image and Terminal execution agree on exit zero.

## Evidence and open scope

Baseline `e5e69808ad62f42142200a461534378ee667448d`: nine native/Terminal exit-zero
positives and nine intended assignment rejections. Each positive emits one
kernel judgment with three bounded proof nodes, 11 declarations, closure size 7,
and 182 post-check arena slots. The baseline regression
`closed_primitive_order_does_not_assume_its_conclusion` fails at its decision-map
assertion. Exact producer hashes and raw observations are retained in the
worktree's `build/proof-kernel-evidence` and qualification records.

The candidate retains the same three bounded proof nodes, with 19 declarations,
closure size 12, and 1,617 post-check arena slots per positive. The closure grows
because reusable fixed laws replace conclusion-specific assumptions; it does not
claim assumption-free arithmetic or improved performance.

This row removes only the closed primitive-order decision assumption within the
existing numeral fragment. Open Boolean conjunction conversion, opaque operations,
construction-budget fallbacks and the broader task acceptance remain open.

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

## Upper endpoint control

On Linux x86-64, the compiler accepted 5 at the upper bound of `Small`.
A scratch copy of [local](local/main.omg) assigned `value = 5u64 as +Small`
and changed the final guard to `remaining == 0`. The existing subtraction
`5u64 - (value as -Small)` reached the success branch. The native executable
exited 0 and Psi returned unit. Both produced empty stdout and stderr.

Changing only the assignment input to 6 made source checking exit 1 at the
cast on line 6 with both [authored diagnostic fragments](invalid_local/expected.txt).
The checker also reported the unprovable subtraction on line 7.

The scratch pair and all nine maintained pairs used the release compiler from
`f98ac2c2c64a8023e728ec1f636960fcba3b2f41` on host `31e28c28376a`.
All nine maintained positives exited 0 natively and returned unit in Psi.
Each negative reported the authored cast diagnostic at its assignment.
