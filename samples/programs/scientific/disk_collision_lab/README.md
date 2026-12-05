# Disk collision lab

A complete console application for event-driven Newton disk collisions. It owns
its model, all-pairs event search, impulse calculation, fixtures, bounded input,
reporting and checks. It uses only the existing standard Console provider and
core IEEE f64 operations. No numerics package or worker output is imported.

Enter one ASCII digit and LF. Cases 0–6 exercise unequal-mass elastic head-on,
grazing, simultaneous independent contacts, separating disks, one-event
budget, inelastic restitution and oblique contact. Cases 7–9 intentionally
reject mass zero, initial overlap and restitution outside [0,1]. Empty input,
non-digits, extra characters before LF, missing LF and CRLF also reject.
The program reads one bounded command; later bytes belong to a later command
and are not consumed. There is no interactive pause.

The declared scientific model is isolated rigid circular disks with no spin,
friction, external forces or walls. Positions evolve linearly between impacts.
Newton restitution acts only along the unit contact normal. At most four disks,
eight events and ten seconds are admitted. Coordinates, velocities, masses and
radii have explicit finite bounds. NaNs fail the comparisons. All initial pairs
are checked for overlap. Momentum and energy-plus-dissipation are checked after
each event at absolute tolerance 1e-9.

The quadratic contact search rejects stationary and separating pairs, keeps
nonnegative approaching roots inside the remaining horizon, and recomputes
after each impulse. It treats relative speed squared <= 1e-12 and radial
products >= -1e-12 as inactive, and admits root slack of 1e-9 seconds before
clamping to zero. These are explicit numerical cutoffs. Exact simultaneous times use lexicographic disk indices.
The simultaneous fixture uses independent pairs. This sequential convention is
not a physical multi-body simultaneous-contact solver. Grazing events record
zero impulse once. Initial touching separating pairs are skipped. The budget
stops before a pending event and reports the last accepted state; it never
advances through an unresolved contact. Reaching exactly the budget with no
pending event still completes.

Contacts emit pair IDs, time, impulse and contact residual. Momentum/energy
rows include elapsed time, both momentum components, kinetic energy and
cumulative dissipated energy. Final disk rows include both position and
velocity components. Output is signed fixed point with six fractional digits.
Capture stdout as the ledger artifact. Exit 0 means completion, 2 invalid
runtime input/model, 3 exhausted event budget, 4 invariant violation.

The independent reference in `data/oracle.md` derives the contact times,
impulses and final states from rational inputs. `data/expected.json` records
the values and the absolute output tolerance of `1e-6`. The program checks
its final state in `data/expectations/expectations.omg`.

From the repository root, run the oblique contact (case 6) on Linux x86-64.
The disk pair meets at two seconds with impulse 0.6. The native executable
writes the event ledger to stdout. Psi writes its ledger and exit status
under the output directory.

```sh
sample=samples/programs/scientific/disk_collision_lab
omega --target linux_x86_64 --build-dir build/disk-collision "$sample/build.omg"
build/disk-collision/omega-program < "$sample/data/case_6.stdin"
omega run --target linux_x86_64 --outputs build/disk-oblique "$sample/build.omg" < "$sample/data/case_6.stdin"
cat build/disk-oblique/stdout
```

Run all fifteen inputs in a fresh output directory to retain each case's
stdout, stderr and termination status.

```sh
omega run --target linux_x86_64 --psi-work-budget 1000000000 --inputs "$sample/data" --outputs build/disk-cases "$sample/build.omg"
```

On Linux x86-64, all fifteen inputs produced identical native and Psi output,
error streams and exit statuses. The seven valid physical simulations matched
the frozen contacts, conservation rows and final disk states.

The source control reads index 2 of a two-entry contact ledger. The checker
must refuse it at the index with the message pinned in
`controls/intended_invalid/expected.txt`.

```sh
omega --check --target linux_x86_64 "$sample/controls/intended_invalid/build.omg"
```
