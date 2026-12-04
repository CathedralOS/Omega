# Validation subjects

Ratified 2026-11-08. Previously, a one-line `omega --check` ran Psi 05 on 837
machines even though the product reached only eight — checking the entire
bundled library on every compile because every build claimed to validate all
source. Under the new rule, a check validates the requested packages in full and
checks only the dependency declarations those packages actually need. A library
gets full validation when it is the subject itself: during its own development,
in a workspace check, or when a project admits, updates, or audits it. No
optimization flag controls this. Exact-key reuse of a checked dependency slice
is permitted (owner ruling 2026-11-12).

The spec lives in [validation subjects](../../spec/build/validation_subjects.md),
with related sections in
[optimizations](../../spec/build/optimizations.md#phase-and-product-boundaries),
[component publication](../../spec/build/component_publication.md),
[acceptance](../../spec/packages/acceptance.md#ordinary-compilation),
[workspaces](../../spec/build/declarations.md#workspaces), and the
[command line](../../spec/build/command_line.md#command-vocabulary). Track work
under `VALIDATION-SUBJECTS` in [TASKS.md](../../../TASKS.md) and delete this
note once implementation and acceptance finish.

The 2026-11-12 follow-up specifies borrowed registration handles for
`Build::validate`, shared registration identity across preparation, and explicit
package roots with a narrow rule for `core`. It also ratifies
`ordinary-library-packages`: shipping `system` or `allocation` alongside the
toolchain does not change their ownership or grant them compiler-intrinsic
status. The two tracks below are independent — decoupling `system` must not
block the validation API and root fixes. This note claims no new implementation
or test runs.

## Decisions

- **Subject set by request:** Validate the selected package; every member on an
  unfiltered workspace check; the admitted revision during admission; and any
  dependency explicitly passed to `Build::validate` via a registration or
  incoming Build binding. Being local, bundled, or editable does not make a
  package a subject.
- **Closure from subjects:** Check every declaration in each subject (including
  unused ones), plus executed Build/preparation entries, product entries, and
  selection obligations — transitively following calls, callable values,
  callbacks, cleanup, types, invariants, contracts, proofs, lemmas, selected
  conformances and laws, layouts, and bindings. Target obligations match only
  what selections commit to under provider selection.
- **Orchestration preserves subjects:** Running a dependency's Build checks only
  that Build's closure, never the dependency's full inventory.
- **On-demand dependency discovery:** Discover needed dependencies during
  checking, leaving deferred bodies in name resolution; any demanded
  declaration receives every normal check.
- **`Build::validate(builder, @registration)`:** Borrows a direct dependency
  registration from the root Build (in Build or Product scope), records a
  full-check request, and only widens the subject set. The normal pipeline
  satisfies it before succeeding; it does not run preparation immediately.
- **Opaque registration handles:** Each immutable handle is copyable and scoped
  to one Build activation and purpose. Preparation and validation share its
  coordinator ID — neither an empty record nor variable name can stand in for
  another registration. Copies survive preparation, expire after the activation
  ends, and completed requests retain the resolved instance and check context.
- **Admission and edits:** Install, update, and audit validate the admitted
  revision in full, failing on any invalid declaration. Editing a consumer never
  promotes unchanged dependencies into full subjects.
- **Reuse and flags:** Reuse checked dependency slices only by exact key (owner
  ruling 2026-11-12), never for the consumer's own package or obligations tied
  to Build selections. `--verify` stays unchanged, and no scope or optimization
  flag narrows a subject. Pruning remains after checking.
- **Release gate precondition:** Before switching the consumer default, ensure
  the toolchain release gate checks every distributed library as a full subject.
  Ordinary package roots keep their resolved owners; `core` keeps its narrow
  toolchain-owned root without inventing a general "bundled package" category.

## Shim

When a separate package imports an application as a dependency, it checks only
the closure it reaches from that application. That is the rule working as
designed, not a loophole: nothing executed, proved with, cleaned up, or laid out
skips checking, and the caller did not ask to validate unreached code in another
package. The compiler checks the requested scope instead of guessing which
package is the "real" one.

## Implementation

1. Audit the release workflow to verify it checks every distributed library in
   full (including unused declarations). Add full-package check jobs where
   missing, preserving resolved owners and the narrow `core` root rule. Do not
   assume the core overlap guard protects `system` or `allocation` without
   checking.
2. Make the subject set explicit request state and thread it through
   orchestration, including dependency Build runs and generated source.
3. Replace post-hoc graph filtering with on-demand discovery during checking,
   extending the dependency graph to follow type and data references that the
   earlier audit missed.
4. Implement borrowed-handle `Build::validate`, the workspace default, and full
   validation during install, update, and audit. Replace the fieldless
   registration return value with a real opaque activation-scoped handle shared
   between preparation and validation, preserving exact Build vs. Product scope
   and recording resolved instance/context idempotently after Build exits.
5. Run the acceptance cases, measure which bodies get checked (including
   preparation and updates), and switch the consumer default.

## Acceptance

| Case | Required result |
| --- | --- |
| Unused invalid function owned by the subject | Check fails |
| Unrelated invalid body in a dependency | Consumer check may pass; checking that dependency as a subject fails |
| Unused subject helper references that invalid dependency body | Consumer check fails |
| Dependency needed only through a type, proof, cleanup, callable value, or conformance | Required checks run and fail if invalid |
| Dependency Build runs during preparation | Its closure checks before running; unrelated dependency bodies stay unchecked |
| Dependency adds an unrelated valid private function | Consumer checking work does not grow |
| `Build::validate(builder, @registered)` on a direct dependency | Invalid unused declaration fails the product check; another Build activation cannot add subjects |
| `Build::validate(builder, @binding)` on an incoming Build library | Invalid unused declaration fails the Build-host check while keeping that package out of Product scope |
| Optional optimizations disabled | Coverage and results stay identical |

### Registration and root controls

- Borrowing or copying a handle refers to the same registration before and after
  preparation. Duplicate validation requests deduplicate by exact resolved
  instance and check context. Preparation must not consume the caller's handle
  or replay earlier Build statements.
- Identical aliases in Product and Build scope denote distinct registrations,
  validated in their own contexts. Reject invalid, forged, stale, or
  cross-activation handles; allow helpers that take the real root builder and
  handle.
- Calling `Build::validate` does not immediately run or certify the dependency;
  the normal pipeline checks it before success, and full checking never executes
  every declaration. Transitive dependencies stay on demanded-closure checking
  unless explicitly added as subjects.
- Reports and publication record resolved immutable instances and contexts —
  never raw coordinator pointers or name strings — and never merge distinct
  contexts just because paths, aliases, or revisions match.
- Check `source/library/core/main.omg`, `source/library/system/main.omg`, and
  `source/library/allocation/main.omg` as their own package roots. `core` keeps
  its toolchain owner; ordinary packages keep their resolved owners. Re-rooting
  must never create a second core or relabel a library as the app's package.
- Keep rejecting overlapping roots, directories merely named core, and attempts
  to swap in replacement primitives. Full-package checking keeps real
  compiler-primitive obligations instead of faking source bodies for them.

## Ordinary library migration

This separate track removes remaining coupling under
[ordinary-library-packages](../../spec/build/declarations.md#ordinary-library-packages):

- Library discovery requires only the `core` directory; a distribution shipping
  only `core` is valid. If a distribution also ships `system`, removing its
  files must fail the distribution digest check.
- Console and its byte-read result belong to their selected package with no
  sealed source identity. `core` keeps the hosted process-exit requirement and
  primitive; target descriptors keep the entry declarations needed to check
  their ABIs.
- Entry-contract discovery currently falls back to bundled `system` source with
  special toolchain privilege when package-graph suppliers are absent. Replace
  that hidden path with ordinary target-declared dependencies and contract
  selection so bundled code never silently mixes with another resolved revision.

A whole-library release digest verifies file integrity; it does not merge
package ownership. Keep distribution contents, declaration owner, compiler
primitive bindings, and selected dependency instances separate, preserving
primitive checks and release integrity rather than removing the checks that
caught the coupling.

Acceptance for this track:

1. A package not using `system` checks cleanly without an installed `system`
   copy (given `core` and target support), with no hidden fallback supplying it.
2. `system` checks as an ordinary package root with its resolved owner,
   revision, and dependencies — installation location grants no special status.
3. Selecting another compatible `system` revision uses only that revision and
   its declared target support, with no bundled-source mixing or special
   privilege inferred from name, path, or signature.
4. A package imitating a compiler-recognized declaration (even with copied
   source bytes) gets no compiler-primitive backing without the exact approved
   binding and owner match, while genuine compiler bridges stay checked.
5. Distribution checks still reject missing or altered files promised by the
   release; making `system` optional never skips manifest/digest verification.

These are acceptance criteria, not test runs performed for this doc update.
Runtime-provider policy lives separately under `sealed-runtime-providers`
([sealed compiler intrinsics](../../spec/build/foreign_bindings.md#sealed-compiler-intrinsics)),
and library renaming is tracked by `LIBRARY-RESPONSIBILITY-NAMES` in
[TASKS.md](../../../TASKS.md) under
[library responsibilities and names](../../spec/build/declarations.md#library-responsibilities-and-names);
this document authorizes neither.
