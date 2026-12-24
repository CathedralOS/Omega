# Bootstrap construction contract

[Whole-chain minimization](MINIMIZATION.md) sets the goal, architecture rules,
and comparison policy. This document defines what construction results mean.
That mandate supersedes the earlier requirement for a single fixed pipeline and
formal correctness certificates at every step. Product Omega's ordinary proof
checking and safety rules remain unchanged in Stage 1+ (`omega0`, `omega`, and
the Rust comparator). Stage 0 (`bootstrap/omega`) is check-light: it performs
sound parsing, resolution, layout, and Alpha lowering without duplicating full
static proof, bounds, termination, or borrow checking.

<a id="selected-execution-chain"></a>

## Variant construction routes

Variants are peers. Each variant specifies its source route, seed, execution
target, resource profile, and completion checks. The original interpreted route
uses the Delta compiler:

```text
Alpha VM + admitted Beta compiler tape
  -> Beta-written Gamma evaluator
  -> Gamma-written Delta compiler
  -> Delta-written Epsilon evaluator
  -> Epsilon-written bootstrap compiler
  -> Omega compiler built for Alpha
  -> Omega compiler recompiles its own source
```

Gamma evaluates the Delta compiler, which emits Gamma source for the Epsilon
evaluator. That evaluator runs the bootstrap compiler. Another route runs the
Delta-written Epsilon evaluator directly in the Gamma-written
[Delta interpreter](delta/interpreter/), skipping Gamma code generation for
that Delta program. The Epsilon program still runs in the Epsilon evaluator;
Alpha serialization belongs to the Omega target. Other variants may compile
intermediate languages, change stages, or use different execution targets.

The bootstrap compiler emits Alpha for the first generation. The Omega
compiler must then emit Alpha from its shared Psi pipeline. The product
is [the ordinary CLI](../source/application/build.omg) selected by
[product.omg](../source/application/product.omg). Its source checks and
lowering are shared across targets. Rebuilding a separate application cannot
establish product self-hosting. A Rust Alpha backend is optional. Rust may remain a development comparator and
report a selected Alpha operation as unimplemented. Native compilation must
still handle an inactive Alpha Build binding under ordinary target-selection
rules.

## Source subjects

The Stage-0 bootstrap compiler implements a frozen, check-light
[documented subset](omega/SUBSET.md) of Omega — enough to parse, resolve, lay
out, and lower the Omega compiler's Alpha bootstrap closure
(`source/application/alpha_main.omg`) to Alpha. Every supported runtime
construct keeps its specified execution meaning, and unsupported runtime
constructs fail explicitly. Stage 0 parses and accepts `requires`, `ensures`,
`terminates`, and ownership annotations without duplicating Omega's static
proof, bounds, termination-ranking, or borrow/aliasing checkers; Stage 1
(`omega0`) enforces the full product Omega language and proof rules on the
unmodified product closure and negative rejection suites. Never weaken the
product Omega language (Stage 1+) or match only specific files or AST shapes.

**Hard ceiling on Stage 0:** Adding new Omega language features, static proof
or borrow checkers, or `SUBSET.md` widenings to `bootstrap/omega/compiler/` is
design-blocked and requires an explicit owner ruling in
[OWNER_QUESTIONS_BOOTSTRAP.md](../OWNER_QUESTIONS_BOOTSTRAP.md). Conservative
authoring and simplifying `source/` (especially keeping `alpha_main.omg`
isolated from hosted-only `PageStorage`/`PageBuffer`/generic declarations) are
preferred over widening Epsilon; two full, independent Omega implementations
are not required. Dependency packages (`core`, `allocation`, `system`, and
others) remain full Omega under
[validation subjects](../wiki/spec/build/validation_subjects.md): Stage 0 loads
only the dependency files and declarations actually demanded by the Alpha
bootstrap closure rather than contorting `source/library/` or implementing
unused full-Omega declarations in Epsilon.

Each variant names its exact sources and dependencies. The interpreted
languages keep their ASCII source rules and manifest formats until a variant
deliberately updates them and validates every consumer. Changing a source file
or manifest invalidates earlier evidence for the old bytes.

The [compiler request](../wiki/spec/build/compiler_request.md) defines the
product compilation boundary. A diagnostic single-source run does not prove
complete package or Build checking. [Terminal Psi](../wiki/spec/terminal-psi/product.md)
remains a product IR, not a required extra bootstrap language.

<a id="refinement-and-admission"></a>

## Construction and acceptance

For every run, record the source, executing implementation, seed, inputs,
target, resource profile, and output. Distinguish malformed source, unsupported
features, program runtime failures, exhausted resources, and implementation
bugs. Publish executable output only after a build succeeds; stale output never
counts as success for a failed run.

A variant is complete when its documented seed and repository sources build the
Omega compiler and that compiler rebuilds itself reproducibly under the same
source and target profile. Test the built compiler's actual behavior, including
rejection cases. The first generation may emit different bytes from its
self-compiled successor, but builds within the same generation and profile must
be deterministic.

Hashes identify exact bytes, tests check behavior, and source audits explain
why we trust an artifact. None of those alone is a formal correctness theorem.
Report observations and assumptions accurately. Comparisons with Rust or other
variants are useful cross-checks, not substitutes for the claimed build.

<a id="native-realization"></a>

## Acceleration and native execution

The [acceleration policy](MINIMIZATION.md#explicit-acceleration) permits
explicit accelerators and development compilers when validated against a
reference route and documented with their extra trust assumptions. Label their
results as accelerated. Never disguise a host compiler that implements language
semantics as packing or launcher scripts. Keep a working reference route even
when a full cold run takes days.

Alpha seeds keep their written tape semantics, checks, and platform
assumptions. Stamping a tape into a VM container does not compile that program
to native machine code. A native variant owns its instructions, ABI, executable
format, and the extra audit work they require. Running on one host does not
prove execution on another host.

<a id="non-lockstep-refinement"></a>

## Future proof research

The retained [Gamma checker](../tests/bootstrap/proofs/checker/README.md) checks
finite ground relations. Its Beta encoding theorem proves exact encoding of one
source into one tape, not that the evaluator implements Gamma. Running a checker
inside an evaluator does not independently prove that evaluator correct.

Formal source-to-execution refinement, proof certificates, and translation
validation are future research, not current construction requirements. Existing
proof formats and rules still govern any claim made with those tools; dropping
the construction requirement does not make an unchecked certificate valid. Do
not add proof code just to satisfy the retired acceptance rules.
