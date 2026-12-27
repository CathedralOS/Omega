# Register allocation

The [stage caller](../allocate_pipeline/allocate_pipeline.omg) tries to
place live values in register views. Follow `plan_registers` and
`place_with_exchanges` to [place_homes](home-assignment/production.omg).
The [Rust allocator](../../../../../../../../source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/README.md) describes its own recovery
order. To see which alternatives run in a hosted build, follow the caller.

## Why did two values get these registers?

Start at [home assignment](home-assignment/production.omg).
[Conflicts](home-assignment/prepared_conflicts.omg) constrain placement,
[affinities](home-assignment/prepared_affinities.omg) favor copies that
can share a home and [recoloring](home-assignment/recolor.omg) can move
an earlier assignment. Compare small problems against the
[exact solver](home-assignment/exact_home_solver.omg).

## What if a value does not fit?

| Constraint | Available procedures |
| --- | --- |
| A live range crosses a call | [Call splitting](cold-call-split/cold_call_split.omg), [interprocedural allocation](ipra/ipra.omg) and [preservation](preservation-compute/preservation_compute.omg) |
| A value needs stack storage | [Spill candidates](runtime-spill-recovery/candidates.omg), [uses](runtime-spill-uses/runtime_spill_uses.omg) and [slots](runtime-spill-slots/runtime_spill_slots.omg) |

For the decisions retained after assignment, see the
[manifest](post-allocation-manifest/post_allocation_manifest.omg).
Return to [frame planning](../README.md) to follow the result.
