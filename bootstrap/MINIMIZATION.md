# Whole-chain minimization

## Objective

Develop competing bootstrap chains that construct the Omega compiler from an
explicitly documented, auditable seed, then use the resulting compiler to rebuild
itself reproducibly. Carry viable approaches through actual end-to-end execution.
The goal is a working, independently reviewable construction, not a collection of
language prototypes. This mandate supersedes the former fixed-topology,
full-language bootstrap-compiler and mandatory formal-certificate requirements.

Prefer the complete construction that a reviewer can most readily understand
and independently verify from the seed. Weigh each stage's implementation cost
against what it lets its successor express. Humans and LLMs must be able to
trace its semantics, control flow, storage, dependencies and trust assumptions.
Complexity near the seed affects every successor. Record execution time as a
secondary cost. A reviewer may choose a slower route to audit fewer mechanisms.

Keep `bootstrap/` for the seeds, language implementations, construction inputs
and their contracts. Host launchers, reference implementations, test fixtures
and optional proof experiments belong under [tests/bootstrap](../tests/bootstrap/).
Keep route measurements in the [development wiki](../wiki/development/bootstrap/README.md).

## Architectural authority

Implementers may change stage count, internal representations, interpreted
versus compiled execution, VM versus native targets, and repository
organization. They may implement and adopt those changes within this mandate;
an architecture experiment does not need a separate owner ruling merely because
it differs from the existing chain. Product Omega's required semantics remain
binding in Omega-in-Omega and the Rust comparator.

**Omega-in-Epsilon (`bootstrap/omega`) feature freeze:** Expanding the Omega language
surface supported by `bootstrap/omega/compiler/`, widening
[SUBSET.md](omega/SUBSET.md), or adding static proof, bounds, termination, or
borrow checkers in Epsilon is **not** delegated. Any such expansion requires an
explicit owner ruling (surface directly to the owners or open a GitHub
issue). Omega-in-Epsilon is a
check-light, sound-lowering compiler: it parses unmodified Omega contract and
termination annotations, performs the resolution and type/layout analysis
required to emit sound Alpha code, and delegates full static proof and safety
enforcement to Omega-in-Omega compiling the unmodified product source
closure and passing its negative rejection suites. Simplifying `source/` to
stay within the frozen Omega-in-Epsilon subset and removing redundant proof-checking
machinery from `bootstrap/omega/compiler/` are explicitly authorized without an
owner ruling.

Variants are peers. Use separate worktrees and branches to advance materially
different approaches concurrently. No variant is designated selected during
exploration. Share useful discoveries and comparison inputs without requiring a
common implementation or premature convergence. A merged variant change is not
selection of that architecture. Group implementations by the language they
run. Each language after Beta can be interpreted, compiled to Alpha or compiled
to native code. Record a tested sequence across those choices with its actual
inputs, hosts and results in the [tested routes](../wiki/development/bootstrap/README.md).

Use **bootstrap compiler** for the compiler that first builds the Omega compiler,
and **Omega compiler** for the product. Historical C/D labels and artifact paths
may remain in old records; they are not the public names. Under the ratified
3-pass Lean Pass-1 fixed-point contract ([CONTRACT.md](CONTRACT.md)), neither
`Omega-in-Epsilon` (Pass 0) nor the disposable Pass-1 `alpha_main.omg` driver
needs to run `PSIART` wire codecs, the full Psi interpreter, Stage 06 proof
search, PCC, or `{hardware}/**` SIMD `asm`; full static verification and
self-reproduction (`pass-2 == pass-3`) happen at native speed in Pass 2 and
Pass 3 on unmodified `source/application/build.omg`. Supported runtime
facilities preserve their specified execution semantics; unsupported runtime
constructs fail explicitly. File/hash allowlists, source-specific recognizers
and manufactured output do not count as compilation.

## Retention test

The Omega-written compiler should follow the structure of
[`source-rust/`](../source-rust) as closely as practical: corresponding
numbered `NN_x-to-y` / `NN_x-to-x` pipeline stages, Psi/Omega ownership
boundaries, representations and core mechanisms, as defined in
[compiler_pipeline_architecture.md](../wiki/drafts/designs/compiler_pipeline_architecture.md).
This is a structural reference, not a requirement for line-by-line translation.
Simplifications and data-layout improvements (such as additive zero-copy
side-tables, flat arenas, pull-stream lexing, or removing `Box`/`Rc`/`BTreeMap`/`Vec`
churn) belong inside the shared pipeline stages and should be backported to
`source-rust/` with measured proof when they pay back during active maintenance
(with large Rust-side structural rewrites gated by explicit owner approval). Keep the implementation
within the [documented self-host subset](omega/SUBSET.md) of the language it implements so that this structural
correspondence does not force every product-language facility into the bootstrap
compiler. Required source semantics and safety checks remain binding.

Every retained language feature, runtime mechanism, tool and sidecar must serve
an actual successor compiler or necessary invocation/validation. Compare deletion,
consolidation and a source refactor before adding machinery. Additional language
breadth must earn its implementation cost by simplifying successor construction.
Intermediate self-hosting is optional, not a goal in itself.

The chain primarily contains the source needed to construct its successors.
Avoid accumulating wrappers, duplicate authorities, compatibility layers or
abandoned experiments. Preserve useful failed approaches in Git history and
concise records. Keep any surviving proof research explicitly outside current
construction acceptance; do not expand it without an actual construction need.

<a id="constraints-on-comparisons"></a>

## Comparisons and execution evidence

Compare real compiler customers and required behavior. Bind each result to its
source revision, inputs, seed, implementation and execution profile. Architectural
variants may use different representations, capacities and trust assumptions;
disclose these differences rather than requiring identical internals. Record:

- implementation and specification burden, storage and control-flow reasoning;
- source/artifact sizes, measured memory and cumulative allocation where relevant;
- cold reconstruction time separately from ordinary development iteration;
- actual outputs, failures and independently reviewed semantic controls; and
- retained tooling and additional trusted components.

For the same customer, identify which sources a reviewer must read, which
stages share an implementation, and which results have an independent check.
Source size, stage count and runs completed within a budget cannot establish
ease of audit. Matching hashes, successful execution and agreement between
reviewers cannot establish correctness alone. Distinguish actual measurements,
conservative bounds, projections and unrun checks. Reproducibility means
repeated construction from the same declared inputs/profile produces the required deterministic result;
first and self-compiled generations need not be byte-identical.

<a id="private-capacity-changes"></a>

There is no elapsed-time cutoff for a candidate. A host operator may budget a
run on a shared machine. If that budget expires, record the last stage and
leave its observation open. A completed replay can supply that evidence later.
Diagnose bottlenecks before declaring an architecture infeasible.
Private capacity tuning is delegated; preserve defined failure behavior and
validate changed boundaries instead of merely raising constants.

## Explicit acceleration

Jets, host development compilers and other accelerators may unblock development
or form a documented variant. Retain executable reference meaning, validate
correspondence on relevant positive and negative cases, disclose extra trusted
components and record actual inputs/results. A reference timeout does not prove
correspondence. Accelerated execution is not reference-chain execution, and an
accelerated result alone does not complete a source-owned construction route.

A tool that supplies source-language meaning is an implementation stage or an
accelerator and must be counted as such. Invocation, packing declared bytes and
reporting do not by themselves make a host tool a language implementation.

## Completion and continuation

A completed variant constructs the Omega compiler from its documented seed and
repository-owned sources, then uses that compiler to rebuild itself reproducibly.
Document all retained trust assumptions and any host/runtime prerequisites. Do
not relabel a partial compiler, toy program, identity check or prototype as this
result. Preserve language safety checks and explicit failure/publication behavior.

Formal certificates proving bootstrap correctness are outside current acceptance.
Clear semantics and boundaries leave room for stronger assurance later; they do
not require speculative proof infrastructure now. Omega's ordinary language
proofs, contracts and safety rules are unaffected by this scheduling decision.

Persist through difficult implementation work. An experiment may end when evidence
supports it: record what failed, what was tried, and what would justify
reconsideration. Neither its first obstacle nor historical investment decides its
fate. Continue viable alternatives and independent work.

## Owner escalation

Make engineering and architectural decisions autonomously within this mandate.
Record unresolved changes to required semantics, trust claims, the goal itself,
or **any proposal to widen `bootstrap/omega/SUBSET.md` or add new language
features or static proof/checker rules to `bootstrap/omega/compiler/`** by
surfacing them directly to the owners or opening a GitHub issue, with
evidence (including why `source/` cannot stay within the frozen subset),
alternatives and a recommendation. Routine architecture choices, removing
redundant Omega-in-Epsilon checker bloat, simplifying `source/` to fit the subset,
documented accelerators and lifting arbitrary private capacity limits already
authorized here are not owner questions. Do not claim guarantees unsupported by
the actual execution route. Continue independent work while genuine owner
questions await answers.
