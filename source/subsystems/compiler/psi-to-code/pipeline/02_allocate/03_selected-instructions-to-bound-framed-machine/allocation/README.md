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
| An operand needs a particular view | [Fixed occurrences](fixed-occurrences/fixed_occurrences.omg) and [copy recovery](fixed-view-copy-recovery/fixed_view_copy.omg) |
| A live range crosses a call | [Call splitting](cold-call-split/cold_call_split.omg), [interprocedural allocation](ipra/ipra.omg) and [preservation](preservation-compute/preservation_compute.omg) |
| A value can be recreated | [Candidate selection](pressure-rematerialization/candidate_and_structure.omg) and [runtime rewrite](runtime-rematerialization/rewrite.omg) |
| Only part of a range needs a register | [Split admission](runtime-split/admission.omg) and [rewriting](runtime-split/rewrite_and_before_use.omg) |
| A value needs stack storage | [Spill candidates](runtime-spill-recovery/candidates.omg), [selection](runtime-spill-selection/runtime_spill_selection.omg), [uses](runtime-spill-uses/runtime_spill_uses.omg), [spans](runtime-spill-spans/runtime_spill_spans.omg) and [slots](runtime-spill-slots/runtime_spill_slots.omg) |

For the decisions retained after assignment, see the
[manifest](post-allocation-manifest/post_allocation_manifest.omg).
Return to [frame planning](../README.md) to follow the result.
