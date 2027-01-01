# Psi product

Psi is the public name of this portable product, regardless of implementation language. The compiler's Terminal Psi stage produces it; that internal stage name is not the artifact, interpreter, or CLI name. The [documentation index](../../README.md) lists its vocabulary pages: [boundary calls](boundary_calls.md), [byte views](byte_views.md), [structural access and owned byte values](structural_access.md), [observations](observations.md), [calls and outcomes](calls_and_outcomes.md), [fact validity](fact_validity.md), [mathematical proof values](mathematical_values.md), [integer proof evidence records](integer_proof_evidence.md), and [structural predicates](structural_predicates.md).

## Semantic boundary

Authored and generated programs converge at [admitted Chi](../chi/chi.md#admission-and-checking).
Only successful lowering and checking permit Psi publication. A Chi artifact
cannot be used as a Psi product or as evidence for native admission.

Source-to-Chi owns parsing, resolution, typing and source preparation.
Chi-to-Psi owns shared expression lowering, proof construction, lowered-form
checking, selected target-neutral optimization and Psi publication in the
[specified order](#optimization-ordering). Psi consumers own provider
selection and installation, target realization, native optimization, ABI
lowering, native code emission and execution machinery. No consumer needs
a source parser or a Chi-specific backend.

Psi is immutable, self-contained, concrete, and post-instantiation. Its meaning depends on no source syntax, typed-tree arena, producer process, instruction selector, or generic runtime. Execution, proof questions, evidence, diagnostics, work accounting, and lowering all point to the same stable values, places, operations, and edges, and every executable choice affecting behavior or obligations has a closed static identity. Author-declared hardware geometry stays semantic; target-selected layout, ABI classes, registers, storage regions, and instructions belong to realization.

An optional portable default root names one concrete executable machine. A boundary declaration is not an executable root, and the portable product carries no target-body family catalog or deployment-tag lookup. Build picks ordinary providers for exact requirement applications, and installation records those choices separately from the immutable program. Switching execution targets never silently swaps a source body or turns a bodyless contract into code.

A declaration-only checking product has no default root or root-service reach. It can keep real scalar-evaluation machines and supplied callable declarations without inventing an executable entry; running or emitting native code requires an explicitly admitted callable or an existing default root.

Selected-composition [behavior exclusions](../build/behavior_exclusions.md) must not depend on optional optimization. Psi therefore keeps each produced body's pre-optimization semantic operations: direct and boundary calls, instruction service contributions, crash causes, and nominal cleanup calls. These are typed operation records, not a producer's policy verdict; the consumer reconstructs the selected closure against the provider catalog and conservative opaque contracts. Historical sites may disappear after optimization — even if an entire machine is deleted, its historical graph node stays. Missing history proves no absence. Canonical ingress checks referenced declarations and verifies that retained history covers the executable body's contributions, though this structural check does not independently prove historical lowering correctness.

Selected boundary-operator applications belong to portable semantics. Each demand names its Psi operation, exact-owner requirement identity, overload coordinate, and declaration-ordered closed type/constant arguments. Psi records these rows before optimization, and their canonical encoding enters program identity. Optimizers must keep the operation and its demand unless they can transport the full link. Provider choice, selected-plan commitments, and executable realizations stay Omega inputs and never define or reconstruct the demand roster.

Psi also stores the checked body candidates for each distinct closed application: selecting callable and package identities, any target tag, body and entry identities, checked contract commitment, and optional specialization identity. This is a catalog of eligible bodies, not a selected provider; Omega joins the target's Build row to it without reopening source or requesting a source-index companion. Explicit requirement package identity prevents same-named requirements from different packages from colliding.

The provider catalog keeps the nominal selecting declaration separate from the realizing callable, so two named maps may share code without merging into one provider. Boundary declarations record their schema owner so whole-interface demand filtering also uses canonical identities; checked selections name that declaration and artifact-local boundary/body IDs, never display labels alone. Each candidate also carries the original requirement and realization callable coordinates from the provider-plan row alongside their closed executable coordinates: identical when unspecialized, or naming the immediate checked template (with any outer application and separate package coordinate, including a toolchain's absent package) when specialized. Receiving policy enumerates the full canonical roster for that original pair and choosing declaration; proposals cannot omit uncalled tuples, and matching runtime signatures establish no join. Admitted selections keep the canonical choosing declaration in the sealed installation even after projecting to an execution body.

The source-free Build proposal carries that selecting declaration with each complete provider plan, since a display label and optional managed package cannot recover a toolchain source owner. Proof-only foreign loan rows use a ContractEvidence role rather than Callable: their schema owner creates no provider demand, and execution cannot install or call them. The in-process native proposal keeps complete declaration-qualified checked choices, their originating plan digest and original row, and closed specialization coordinates; lowering consumes that projection once, matching its choosing declaration against canonical candidates. Shared physical code never merges choices — native call custody rejoins the exact installed conformance rather than guessing a provider from the callee, and physical settlement commits that exact choosing declaration.

Source-produced machine bodies carry a portable checked declaration identity: exact-owner callable and initial state, contract commitment, and optional specialization template/commitment. Optimization preserves this identity on surviving machines. It identifies the checked input rather than replacing the body's semantic proof or native ABI/resource admission.

Checked callback applications record their registrar operation, static-machine binder ordinal, requirement identity, published contract, and selected body identity in Psi. A compilation-local occurrence number links target placement to this row and survives pruning, though it is not independently authoritative. Multiple callback binders may share one registrar. Native settlement reads these rows instead of a parallel source-call catalog, requiring the callback artifact's entry declaration to match the selected body in the caller's demand with no source-side lowering receipt. Callback body correspondence and target ABI/installation evidence stay separate obligations. Native callback function identities are scoped by the caller's canonical Psi identity and placement ordinal; linker names derive from that portable identity rather than source-arena coordinates or separate private symbol strings.

The reference interpreter runs the portable semantics directly, and native code implements the same semantics. Differential agreement tests implementations rather than defining the language.

[Checked assembly](../language/assembly.md#interpreted-execution) crosses this boundary as typed operations carrying exact target semantics, operand and place identities, authority, persistent-state effects, and control exits. Use ordinary operations whenever they express the instruction completely; otherwise record the catalog identity and executable semantics rather than raw text, register allocation, or clobber-only summaries. Scratch state never becomes an implicit cross-block input. Assemblies declared [`verbatim`](../language/assembly.md#verbatim-assembly) carry their verbatim emission contract across the Psi boundary so native realization preserves the exact authored instruction sequence without rewriting, reordering, or elision. Consumer admission checks instruction/environment coverage; having a native encoder does not prove interpreted support.

Concrete service closure keeps fixed declaration contributions (including services from declared synchronous calls) separate from installation-selected requirement bounds. Checking unions those contributions and retained calls from the selected entry. An inert checked callback does not erase its declared Console promise, and a declared Console stays concrete even when an installation bound also contains Console — subtracting the bound from a flattened ceiling cannot recover that split. These declarations are semantic contract inputs, not proof evidence records or generic-substitution receipts.

Callable declaration headers record source supply and remaining type-parameter arity independently of emitted bodies; a concrete emitted body does not prove a nongeneric source declaration. Headers also record checker-normalized realized synchronous calls, naming each target's boundary declaration and package (with an exact application when concrete, or explicit absence when abstract). An unavailable summary keeps its refusal reason rather than turning into an empty call set. Selected-provider cycle policy consumes these summaries, while executable admission checks installed call closure independently.

Under [selected-provider cycle policy](../language/effects.md#direct-synchronous-invocation), requirement dependencies are not edges to every eligible supplier. Composition resolves each provider-controlled call for its exact application and target while preserving direct calls and conservative callback or native alternatives; unselected suppliers add no hypothetical edges. Keep these distinctions through checking, lowering, publication, and replacement, and never turn an abstract or unavailable target into an empty call set.

## Secret data

The checked product preserves [classification](../language/secret_data.md),
the data dependencies of comparisons and eager selection, and the exact
sites and reach of explicit releases. Preserve those facts across calls,
storage versions, joins and serialization even where public and secret
carriers have identical layout. Reject inconsistent or missing evidence
for a protected flow. Release applies only to its result. No later pass
may reinterpret a secret source or another use of it as public.

For [checked timing-state operations](../language/assembly.md#checked-timing-state),
retain exact architectural effects, feature and synchronization requirements,
and the relationships between saves, protected uses and restorations.
Independent checking must reject invalid or missing evidence. A matching
scalar value alone cannot stand in for a saved state.
Ordinary classified operations remain portable. Native timing transitions
chosen during lowering need no source-level guard or target-specific
parameter in a portable signature.

Interpretation and native publication each require a compliant realization
for the protected flows they execute. Containment alone supplies no timing
guarantee. Ordinary trust rules still govern separately supplied artifacts.

## Publication and separate consumption

Compilation may stop at Psi, allowing a later interpreter or native lowerer to consume the exact artifact under host-supplied authority. Trust attaches to the exact artifact and its producing process (including an accepted separately built library) and comes from the receiving host; an artifact's digest, producer name, or self-reported checked flag never authorizes execution by itself.

| Input and requested use | Admission |
| --- | --- |
| Trusted producer's exact artifact, interpreted | Reuse checked judgments; prepare execution and enforce concrete operation checks. |
| Trusted producer's exact artifact, native | Reuse checked judgments for optimization and lowering under the selected installation contracts. |
| Untrusted artifact, interpreted | Admit for contained interpretation through a containment-audited interpreter and host bindings. [Standalone interpretation](../build/embedding.md#standalone-interpretation) uses this route for saved Psi. |
| Untrusted artifact, native | Refuse. This contract provides no guarded native lowering route. |
| Untrusted bytes, inspection | Bounded canonical decoding and structural validation; no execution or installation authority. |

Every public execution entry, including embedding APIs taking raw bytes or caller-supplied modules, enforces this split. An execution trust witness records the host's authorization for the exact artifact digest and producer; copying those identifiers from the artifact is not enough. Internal stages may reuse trusted immutable outputs without rechecking, while changed bytes or a different producing process require a fresh admission decision.

The portable envelope carries canonical semantics, contracts, mathematical claims, exact subjects, selected operations, assumptions, dependencies, pre-Terminal selection provenance, and optional debug info. A mathematical proof evidence record carries a proof term, its expected type, and the declarations and assumptions under which the kernel can check it. These records are canonically encoded and decoded per [encoding](../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#mathematical-proof-evidence); their presence grants no truth, execution authority, or producer trust, and receipt needs no kernel replay (source proving keeps its local kernel).

A trusted producer's judgments cross the artifact boundary with their exact subjects, substitutions, and assumption dependencies, so the consumer neither rediscovers source theorems nor replays transported derivations. Trusting a producer never waives the receiver's assumption, installation, or authority policy. Source-to-artifact correspondence and faithful native realization stay trusted compiler duties.

The interpreter checks actual bounds, storage liveness, access permissions, operand safety, and resource limits regardless of asserted facts. An invalid operation raises a defined guest fault even when no crash route is declared; published crash guards describe permitted failure rather than replacing runtime safety checks. Budget exhaustion keeps its defined pause or refusal outcome, and neither faults nor refusals roll back host effects.

Host grants and installed bindings bound actual reach. Untrusted guest metadata cannot grant capabilities or satisfy qualifications a host adapter needs; any crossing offered to untrusted code must enforce its permissions, limits, custody, and value rules dynamically or stay unavailable. Containment guarantees safe execution within those bounds, not true source theorems or crash-free execution. Only trusted inputs may feed facts into optimization or native lowering.

[Loading and preparation](../build/embedding.md#loading-and-preparation) separate inspection from execution admission under shared input and aggregate work limits. Preparation builds declaration-dependent check plans once so dispatch validates actual values without proof search or repeated table scans.

Program meaning, installation choices, and debug info have separate identities. The manifest is derived from the sections rather than trusted as redundant input.

Nominal declarations keep their original owner and owner-local identity, including [content-identified anonymous roots](../build/declarations.md#default-builds-and-anonymous-owner-identity). Dependencies preserve those identities across separate builds without re-owning imported declarations; this provenance is distinct from the product's semantic digest and native realization. Reloading or moving a product never renames its declarations, no global history catalog decides identity or acceptance, and products missing required provenance reject the nominal import rather than guessing from a path or spelling.

Optimization validation records Psi-local selections and input/output semantic identities, and decoding rejoins the output identity to the semantic module. Consumers accept only the canonical vocabulary and reject unsupported or stale forms.

Every authoritative vocabulary extension must define its encoding, execution, reconstructed obligations and admissions, proof rules and soundness argument, interpretation, lowering rules, and work identity. Incomplete consumers reject unsupported forms; metadata-only support is not executable support. Obligation-affecting policies are closed operation variants, not ordinary values that require constant folding to discover the question. Adding sound proof lemmas does not alter operation or program identity.

### Named mathematical exports

A receiver can check a named
[machine equation](../proofs/mathematical_bindings.md#named-mathematical-definitions)
from saved Psi without the source compiler. For example, a package can publish Cantor's diagonal
argument even when its product contains only mathematical definitions.

```omega
use cantor.omg as cantor;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "cantor" };
    Build::export_mathematics::<|cantor|::diagonal>(builder);
}
```

`omega --emit-psi cantor.psi build.omg` saves the selected definition in
`cantor.psi`. This requires no executable entry, dummy machine or data
carrier. The same [Build selection](../build/scoped_execution.md#selecting-product-declarations-without-executing-them)
can accompany executable code. It creates no runtime entry or authority.

**Publication.** With no selections, omit the export table and skip its
construction. Otherwise publish the exact selected roots in one optional,
versioned table covered by the artifact's integrity checks. Each root binds
its package, module, canonical declaration name and checked source content
identity to a declaration with its full universe parameters, kernel type,
premises, transparent body, checked guarantees and exact assumption
dependencies. A receiver must check the equation under its premises and
require them at each use. Reject a representation that would let a constrained
equation unfold unconditionally. Two definitions of the
same type remain independently addressable.

Use the [mathematical evidence encoding](../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#mathematical-proof-evidence)
for terms and declarations. Share terms and dependency-ordered declarations
across roots. Publication consumes resolved identities and checked terms
carried through the normal pipeline. It must never re-elaborate source or
infer an export from a type match, declaration order or carrier key.

For each root keep the transitive dependencies of its statement, body and
conversion. Selecting a transparent definition discloses the required
transparent private helpers, including those from imported packages, without
making them selectable roots. Exclude unrelated declarations from the export
table. Retain opaque dependencies as explicit assumptions with their exact
[trust identities](../proofs/mathematical_bindings.md#assumptions-and-executable-demand).
Keep enough evidence to recover dependencies through aliases, statement-only
references and uses erased by normalization. Failure to represent or check
any selected root, incomplete dependencies or exhausted output budgets
fail publication of the whole artifact.

**Independent checking.** A receiver supplies the expected identities,
universe parameters, statements and allowed assumptions independently.
Within the artifact's input and work limits, validate integrity and canonical
structure, check the shared signature in a fresh kernel context, and recompute
each root's dependencies from the evidence. Reject inconsistent tables,
missing dependencies, unsupported terms and invalid judgments. Check each
requested root against its expected statement and reject any ungranted
assumption it uses. A grant needed by one root need not be granted to accept
an independent root.

This check works with or without the [modular proof ledger](../build/compiler_storage.md#modular-proof-reuse).
Ordinary loading and execution keep their existing trust rules. A successful
check establishes the supplied judgment under the admitted assumptions.
Binding it to an actual source revision requires trusted provenance or
independent reproduction. A name and digest supplied by the artifact alone
cannot establish that correspondence.

## Build-owned companion

The target-neutral module keeps every supplied named implementation under its own declaration identity and requirement-satisfaction edges; it never groups source bodies into target-tagged same-path families or invents a portable family head. Target realization data rides alongside the module in an owned build companion keyed by target: profile, ProgramEntry, target-constrained provider plans, external-binding requirements, compiler-builtin proposals, and pending Omega optimization selections. These rows are not executable semantics in Psi, and holding them grants no realization authority.

Omega chooses implementations from those Build provider rows rather than target modifiers on source declarations. Every implementation checks independently of selection, while ABI, import, layout, and ISA applicability are checked at realization. The portable module contains no executable target-family catalog.

An unused representation application is not a validated target plan. [Demand-driven layout formation](../layouts/plans.md#layout-demand-and-validation) keeps ordinary source checking while deferring target geometry until a consumer, entry, or selected Build-row closure needs it. Another declared target row still counts as a consumer even if outside the emitted target set, and no later consumer may mistake the absence of earlier demand for layout acceptance.

The companion binds each target's pending selection to the complete build-selection identity, while the artifact independently records which Psi selections already ran. A receiver must admit that exact pending selection using its own target catalog and local authority, or reject realization without invalidating portable semantics. Without a target companion, physical selection belongs to the receiving authority.

Source-declaration receipts may separately record author intent, entry identity, provider selection, and target closure, but they must rejoin the canonical artifact and cannot inject executable choices absent from Psi.

## Optimization ordering

The pipeline runs in one fixed order: structural elaboration, lowered-form check of the unoptimized program, selected Psi passes in one canonical order, the same lowered-form check of the optimized program, and Terminal publication. The unoptimized check decides source validity — optimization can never make an invalid program valid. Published Terminal Psi carries the verdict and evidence of its own check, never evidence carried over from its input, with no evidence transport across passes. These passes form the Psi phase and run before publication in the canonical order of [phase and product boundaries](../build/optimizations.md#phase-and-product-boundaries). Later consumers reuse the published verdict under [publication and separate consumption](#publication-and-separate-consumption).

An empty pass selection is the literal identity: it runs no passes and no second check, leaves output equal to input, builds no rule candidates, transforms, or pass manifests, and never selects an alternate pipeline.

Every Psi pass reads and writes well-formed lowered Psi in the unsealed Terminal module representation produced by structural elaboration. The checker does not know which passes ran and has no pass-specific or combination-specific branches or adapters. If the second check rejects a pass's output, that is a compiler defect reported as such, never a source diagnostic.

The lowered-form check does not prove behavior preservation; per-pass input/output validators and Psi-versus-native agreement do.

Producers must reject any selection naming an unsupported pass. A selected pass that makes no rewrites still triggers the second check and gets an execution record.

Later Omega phases optimize their own representations while keeping the canonical Psi identity; they cannot mutate the published module or reselect a Psi pass. Rollback may remove a selection only at a phase that actually runs, and reports distinguish effective Psi selections from pending native ones.

A schema-derived semantic plan belongs in Psi only if its carrier and validator live at the representation level or lower, contain no backend types, and can be reconstructed before assignment or emission. Assigned homes, call placement, relocations, and emitted bytes belong downstream.

## Accounting and subsequent products

Program identity and work-schedule identity are independent: changing a work schedule alters accounting without changing program meaning. Semantic caches key on semantics and program identity; cost evidence also keys on the schedule. [Logical work](../resources/logical_work.md) and [spatial resources](../resources/storage.md) govern those contracts.

Executable publication stages and replays image bytes, while installation is a separate authority-bearing step; neither native lowering nor the build companion performs deployment admission silently. See [native products and component publication](../build/component_publication.md) for installed provider/progress closure, runtime custody, and transactional publication, [content custody](../resources/measure.md) for installed root accounting and conservation, and [access policies](../resources/access.md) for resident occurrences.
