# Machine values and some packages replace dyn

Ratified 2026-11-06. Programs select runtime behavior via machine values stored
in ordinary data. `some S` packages a concrete type per value while keeping
dependent fields linked. All `dyn` source syntax is retired, including the
captured extension. Static traits, named implementations, checked laws, and
[typed static parameters](../../spec/language/generics.md#typed-static-parameters)
such as `const F: machine(value: u32) -> u32` remain.

Source rules live in [machine values](../../spec/language/machine_values.md)
and [some packages](../../spec/language/some_packages.md); the
[Terminal contract](../../spec/terminal-psi/dynamic_dispatch.md) governs
carried evidence and indirect calls. The baseline uses indirect calls with
sized borrowed or owned state and uniform field layouts—no global witness
table, hidden allocation, or anonymous closures. Owned hidden state follows
[owning some packages](owning_some_packages.md); optimizer devirtualization is
optional.

## Migration ownership

`RESTORE-DYNAMIC-DESCRIPTOR-AND-TABLE-CUSTODY` in [TASKS.md](../../../TASKS.md)
owns this migration, folding in the earlier
`DYNAMIC-IMPLEMENTATION-SELECTION-MIGRATION` work. Existing descriptor,
envelope, and host coverage must migrate, not drop. This note ratifies
documentation only and claims no compiler support or test outcomes.

1. Parse and lower callable types with full structural contracts; allow closed
   named machines and trait members as runtime values. Keep static machine
   parameters and remove `dyn` syntax and coercions.
2. Lower `some` type binders, infer construction witnesses, and reject
   mismatched or non-uniform fields. Carry binder-to-field links as typed
   evidence across literals, fields, parameters, returns, arrays, and
   containers.
3. Build checked plans for stable openings, correlated projections, active
   contracts, reborrows, moves, copies, joins, and no-escape using exact places
   and captured indices rather than syntax recognizers.
4. Carry descriptor and package evidence through lowering, Terminal encoding,
   external checking, Psi, native calls, and replay. Delete legacy whole-trait
   runtime tables while keeping static conformance evidence. Bump codec markers
   together so old bytes are never misread.
5. Migrate affected `traits/`, callback, effect, and resource fixtures and
   samples while preserving behavior. Drop `_` capture-map and fused-roster
   design dependencies, and update compiler READMEs as work lands.
6. Connect code and borrow lifetimes to replacement tracking and component
   proxy calls. Enforce boundary plans; stable indirect layouts never grant
   permission to unload live code or state.

## Acceptance

Pass the same object through all nine value placements, including container
inserts from generic helpers and runtime branches, using focused
positive/negative pairs rather than new frozen facts matrices. Run migrated
`runtime_dyn_*_exit` and other tests on all four hosted targets (native and
Psi), attribute every pass/fail shift, and record clean source commits.
Required coverage:

- Direct static `const F: machine ...` selection beside runtime machine fields;
  rebinding descriptors, passing operation records, and separate source/sink
  callables. Reject wrong signatures, stronger preconditions, weaker
  postconditions, undeclared effects, and null or forged descriptors.
- Heterogeneous `Reader` arrays/vectors with matching state and callables;
  reject mismatched state, inline unknown-layout `S`, and unsized witnesses.
- Stable indexed subjects pass; changed indices, replaced packages, stale
  projections, or mismatched package pairs reject without losing disjoint
  facts. Moves and copies preserve equality evidence and ownership.
- Reject escaping local state, duplicate mutable access, and witness escape;
  full repackaging and concrete returned borrows follow normal lifetimes.
  Removing an entry transfers its loans; consuming it drops them only when no
  dependent loan remains. Mutable calls update the original target.
- Active `requires` plus carried `ensures`, effects, progress, crash, and
  resource proofs hold through unknown callees. Building a package never
  proves preconditions permanently; cross-operation laws need explicit evidence.
- Finite value-family contracts keep complete declared tuples regardless of
  target discovery. Adding a callable or package adds no global roster or
  layout identity; optimizations keep indirect-call behavior and cost.
- Terminal/native agreement, forged-evidence rejection, versioned codec
  migration, live code/state lifetime retention, safe drain/migration, and
  component-boundary proxies.
