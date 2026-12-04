# operator_requires_effects

Runnable probe; no standard-library dependency. `omega run main.omg` must exit 0
natively after `omega packages update --project .` reviews the local package inputs.

A boundary operator's operand `requires` is discharged through an
effect-bearing call: the boundary trait `Integer` declares
`machine == equal ... requires right >= 0`, and
`prepare(@mutable held) ensures value >= 0` — `prepared == held` after
`let prepared = prepare(@mutable held)` proves the right operand after the
effect lands. The operands are `i32 in Counted`, the probe's own domain home:
bare i32 operands would join the core's primitive `==` family.
`build.omg` selects the named implementation `CheckedEquality` as the
`Integer` provider, so the comparison runs its body. The trait's token fixes
`==` to that slot; the Build row supplies only its provider and cannot
activate or change the token binding.
