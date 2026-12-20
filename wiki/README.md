# Omega documentation

| Directory | Read it for |
| --- | --- |
| [learn/](learn/index.html) | Illustrated field guide for reading Omega and supervising agent-written code. |
| [language_guide/](language_guide/language_guide.md) | How to write Omega: a tutorial starting from code. |
| spec/ | Current contracts, organized by subject. |
| [benchmarks/](benchmarks/README.md) | Latest per-host compiler cost and generated-code runtime benchmarks. |
| [proposals/](proposals/README.md) | Proposed changes, not current rules. |
| [drafts/](drafts/README.md) | Temporary investigations and implementation plans. |

The specification uses grammar, definitions, rules, tables and examples where
useful; it is not claimed to be fully formalized. Implementation details belong
beside code. Accepted language and required guarantees are independent of compiler
delivery. Put gaps in the existing owning task on [TASKS.md](../TASKS.md), not a
parallel progress ledger. Keep normative limits, trust assumptions and evidence
requirements in the spec; they are not implementation status to delete.

## Current rules, not historical layers

State the current rule once at its owner and link to it. Correct contradictory
examples directly. Keep a design's reason when it prevents a recurring mistake;
remove superseded rulings, completed migrations, obsolete fallback instructions,
stale pass totals and chronology. Git already retains that history. A recorded
run establishes only its exact revision, host and tested behavior.

Before release, obsolete source spellings and internal formats need no
compatibility aliases, parallel decoders or migration dialects merely to keep
development artifacts working. This does not remove the current format
discriminator or exact schema identity: incompatible bytes must reject rather
than be interpreted under a new layout. Package pins, producer authorization,
selected-provider identity and contracted runtime replacement are live correctness
mechanisms, not historical baggage. The [encoding contract](../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md)
owns these requirements.

A missing implementation, test or difficult repair stays with its owning task.
Escalate a genuinely unresolved language, architecture or trust choice to
[OWNER_QUESTIONS.md](../OWNER_QUESTIONS.md), naming the customer and the contracts
checked. Do not reopen a settled rule because its implementation is unfinished.

## Guide and specification

| | Guide | Specification |
| --- | --- | --- |
| Answers | What do I write? | What is true in every case? |
| Leads with | A code sample | The rule |
| Covers | What most code needs | Complete behavior, including rejection and why |
| When incomplete | Link to the rule | Escalate the actual choice to Zac or Jarod |

Close an owner question by applying the owner's ruling to the governing text
and affected examples, updating references and removing the entry. Guides
illustrate the rule rather than maintain another exception list. Proof failures
also need precise terminology: unsupported implementation, a missing required
automatic discharge, an unestablished goal and resource exhaustion are distinct
outcomes under [proof contracts](spec/proofs/contracts.md#required-automatic-discharge).

Release-facing examples need owning tests for their advertised behavior.
Deliberately invalid examples must reach the intended rejection, not merely
fail. Prefer maintained source and its tests to copied implementations or old
pass stamps. Label illustrative or unexecuted code honestly; documentation edits
are not execution evidence. Native/Psi agreement covers the tested execution,
not source-meaning errors already shared by both routes. See
[verification placement](../source-rust/subsystems/compiler/README.md#verification-placement).

## Public names

Use **Psi** for the portable IR, artifact, interpreter and public commands.
Use **Terminal Psi** only for the internal compiler stage or representation,
particularly when distinguishing it from typed source forms. Internal crate
paths and wire/type identifiers keep their names. Do not make the stage name a
public product label. Source terminal transfers and outcomes are unrelated and
keep those terms. The [command-line contract](spec/build/command_line.md) owns
public spellings.

## Current specification subjects

- Source semantics: [invocation contracts and live facts](spec/language/state_contracts.md),
  [data and literals](spec/language/data_and_literals.md),
  [patterns and dispatch](spec/language/patterns.md),
  [modules and visibility](spec/language/modules.md),
  [ownership and multiplicity](spec/language/ownership.md),
  [lifetimes and carried borrows](spec/language/lifetimes.md),
  [concurrency and atomics](spec/language/concurrency.md),
  [machines and refinement](spec/language/machines.md),
  [semantic reflection and typed visitation](spec/language/reflection.md),
  [named conformances](spec/language/conformances.md),
  [generic applications](spec/language/generics.md),
  [termination and progress](spec/language/termination.md),
  [process exit and abandonment](spec/language/process_exit.md),
  [domains and qualification](spec/language/domains.md),
  [value-dependent facts and views](spec/language/dependent_values.md),
  [service reach and operational ceilings](spec/language/effects.md),
  [inline assembly](spec/language/assembly.md),
  [interpreted instructions and environments](spec/language/assembly.md#interpreted-execution),
  [semantic evaluation](spec/language/evaluation.md),
  [expressions and operators](spec/language/expressions.md),
  [constants](spec/language/constants.md), [numeric values and bounds](spec/language/numeric_values.md),
  and [counts, indices and addresses](spec/language/counts_and_addresses.md).
- Representation policies: [layout plans](spec/layouts/plans.md),
  [size and alignment queries](spec/layouts/plans.md#size-and-alignment-queries),
  [native code regions](spec/language/counts_and_addresses.md#native-code-layout-queries),
  [recasts](spec/layouts/recasts.md), and [codecs](spec/layouts/codecs.md).
- Mathematical proofs: [foundation and checking judgments](spec/proofs/foundation.md),
  [mathematical bindings and logical hypotheses](spec/proofs/mathematical_bindings.md),
  [native inductive profile](spec/proofs/inductive_profile.md),
  [contracts, bundles, normalization and trust](spec/proofs/contracts.md),
  [stable index identity and proved compatibility](spec/proofs/contracts.md#licensed-normalization),
  and [relations and quotients](spec/proofs/quotients.md).
- Runtime data/code interfaces: [machine values](spec/language/machine_values.md)
  and [some packages](spec/language/some_packages.md).
- Psi: [product](spec/terminal-psi/product.md),
  [calls and outcomes](spec/terminal-psi/calls_and_outcomes.md),
  [control flow and ranking](spec/terminal-psi/control_flow.md),
  [boundary calls](spec/terminal-psi/boundary_calls.md),
  [byte views](spec/terminal-psi/byte_views.md),
  [structural access and stores](spec/terminal-psi/structural_access.md),
  [structural predicates](spec/terminal-psi/structural_predicates.md),
  [loan resources and compatibility](spec/terminal-psi/loans.md),
  [structural claims and cleanup](spec/terminal-psi/ownership.md),
  [runtime callable dispatch](spec/terminal-psi/dynamic_dispatch.md),
  [observations](spec/terminal-psi/observations.md),
  [encoding](../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md),
  [fact validity](spec/terminal-psi/fact_validity.md),
  [mathematical proof values](spec/terminal-psi/mathematical_values.md), and
  [integer proof evidence records](spec/terminal-psi/integer_proof_evidence.md).
- Resources: [logical work](spec/resources/logical_work.md) and
  [storage](spec/resources/storage.md),
  [external-entry stacks](spec/resources/entry_stacks.md),
  [conserved measures](spec/resources/measure.md),
  [indexed erased linear custody](spec/resources/indexed_custody.md),
  [authority and qualification](spec/resources/authority.md),
  [core memory and mappings](spec/resources/memory.md),
  [access policies](spec/resources/access.md),
  [device custody and ordering](spec/resources/device_access.md),
  [resources across suspension](spec/resources/suspension.md),
  [runtime-sized activation storage](spec/resources/activation_storage.md),
  [bounded byte input](spec/resources/bounded_input.md), and
  [bounded growth](spec/resources/bounded_growth.md).
- Build: [command-line tools](spec/build/command_line.md),
  [declarations and package identity](spec/build/declarations.md),
  [dependency scopes, product references and isolated I/O](spec/build/scoped_execution.md),
  [configuration and targets](spec/build/configuration.md),
  [recorded proof-work policy](spec/build/configuration.md#proof-work-policy),
  [portable platform services](spec/build/platform_services.md),
  [requirement-based test groups](spec/build/testing.md),
  [selected-product behavior exclusions](spec/build/behavior_exclusions.md),
  [optimization selection and validation](spec/build/optimizations.md),
  [validation subjects](spec/build/validation_subjects.md),
  [target slots and entry roots](spec/build/entry_roots.md),
  [UEFI entry and handoff](spec/build/uefi_entry.md),
  [installed external roots](spec/build/external_roots.md),
  [boundary calling plans](spec/build/calling_plans.md),
  [boundary signature shapes](spec/build/boundary_shapes.md),
  [foreign binding values](spec/build/foreign_bindings.md),
  [foreign storage and lifetime](spec/build/foreign_storage.md),
  [machine-state evidence](spec/build/machine_state_evidence.md),
  [provider selection](spec/build/provider_selection.md),
  [native borrows and Unsafe admission](spec/resources/native_borrows.md),
  [embedding and interpreted components](spec/build/embedding.md),
  [task activation and lifecycle](spec/build/task_runtime.md),
  [service permissions](spec/build/permissions.md),
  [opaque representations](spec/build/opaque_representations.md),
  [execution and generated source](spec/build/execution.md),
  [observations and reproducibility](spec/build/observations.md),
  [compiler storage](spec/build/compiler_storage.md),
  [standalone compiler request](spec/build/compiler_request.md),
  [native products and component publication](spec/build/component_publication.md),
  [macOS applications](spec/build/macos_application.md),
  [private callbacks](spec/build/private_callbacks.md),
  [interrupt obligations](spec/build/interrupt_obligations.md),
  [hardware materialization](spec/build/hardware_materialization.md), and
  [executable installation](spec/build/executable_installation.md).
- Packages: [source selection](spec/packages/sources.md),
  [staged package inputs](spec/packages/staged_inputs.md),
  [version 4 project locks](spec/packages/locks.md),
  [declaration and carried-type boundaries](spec/packages/boundaries.md),
  [core and ordinary libraries](spec/packages/toolchain.md),
  [compiler-derived review](spec/packages/review.md),
  [acceptance](spec/packages/acceptance.md), and the
  [workflow guide](language_guide/packages.md).

[Collection design](development/collections.md) covers operation costs, service
reach, reproducible iteration, library allocation strategies, dense collections,
and phased workspaces for library authors.

Bootstrap contracts live beside the chain; start at
[edge contracts](../bootstrap/CONTRACT.md) and
[minimization](../bootstrap/MINIMIZATION.md). Alternative-chain tradeoffs are
[reference notes](drafts/reference/bootstrap_chain_alternatives.md), not a replacement proposal.

For AI researchers curating corpora, designing RL verifiers, or evaluating
models on Omega, see the [AI training guide](development/ai_training_guide.md).

[Execution tasks](../TASKS.md) track implementation;
[owner questions](../OWNER_QUESTIONS.md) hold unresolved decisions.
