# Build execution and generated source

[Build declarations](declarations.md) define project metadata and activation-scoped Build operations. Build execution runs with explicitly delegated filesystem backing—confined snapshot/staging by default—and requires opt-in grants for any effect beyond that baseline. It is separate from the hermetic evaluator used for constants and proofs.

## Admission before execution

1. The invoker supplies the root Build's source, package bindings, and execution backing. Package management resolves and reviews the Build's libraries, and the compiler resolves the imports needed to check it. Admission verifies the Build's executable closure, selected services, and restricted requests before the interpreter runs the first statement.
2. The interpreter runs the Build once. Each executed product-library registration locks in its source, alias, and delegated context before the coordinator schedules acquisition. An import statement alone triggers none of this.
3. For each dependency, package management reviews its source and applies the same pre-entry checks to its child Build under the child's supplied bindings and backing. Child libraries and generated files can feed later stages, but never add imports to a running parent or child.
4. When the entry returns, the coordinator joins every outstanding dependency job, rejects failed, cyclic, unresolved, or unadmitted edges, and freezes the normalized plan.
5. The coordinator freezes the filesystem view for the next stage, and the compiler checks the Product along with its selected declarations, targets, and behavior exclusions against that view.
6. The driver discovers registered test roots, admits their execution authority, and runs enabled [test groups](testing.md). It validates required outputs and publishes one immutable result set only after all required tests pass.

The application coordinator orchestrates this pipeline: package management handles resolution and review, the compiler checks each program, and the interpreter executes and resumes admitted code.

[Scoped execution](scoped_execution.md) separates the build execution profile from the product target and defines the deterministic snapshot/staging protocol and linear output lifecycle. A running Build cannot inspect its unfinished component or execute source it just generated for the next stage.

The compiler checks [behavior exclusions](behavior_exclusions.md) over the product's full selected execution closure before publishing it. Exclusions never allow build-time inspection of an unfinished product or change the build entry's own admission. Physical exclusions also require complete mechanism classification before admitting the realized product.

A Build's exact imports, contracts, and authority needs are known before it starts. Every supplied provider must satisfy its requirement and pass review and admission before use. Suspension preserves the checked program, live loans, and resources. [Checked Build stages](scoped_execution.md#checked-build-stages) explains how a subsequent compilation receives different inputs.

Reach, authority roots, retained storage, resource limits, failure modes, and termination must all fit the executor's policy. Any blocking operation must expose the progress or failure premise needed for the build entry's termination contract. Service reach need not be empty, but no host service is ambient.

Resolver authority stays separate from build authority. Retrieval checks lineage, revision resolution, object and content digests, archive path confinement, expansion limits, and immutable output bytes—without attesting the ambient transport or executor. Dependency code never receives resolver credentials or the root's filesystem, process, secret, or acceptance authority; each dependency runs in its own admitted scope. Selecting a runtime provider never bypasses delegated backing or stage admission, and extra host effects require real capabilities and accepted policy.

## Restricted build requests

A Build can admit [native borrow operations](../resources/native_borrows.md) for its output product, while its own interpreted execution stays bound by the caller's ceiling and interpreter support.

Ordinary computation, admitted immutable inputs, private staged outputs, and bounded diagnostics belong to the [default build protocol](scoped_execution.md) and need no unsafe-build approval just because a dependency supplies the code. That baseline grants no arbitrary live filesystem, process, network, credential, or resolver access. Unsupported host operations remain unsupported—approval cannot conjure a missing protocol.

Checked build contracts surface any request beyond that baseline, including calls through local helpers, installed dependency bindings, or prerequisite dependency Builds. No nested call, dependency edge, or accepted runtime permission hides or authorizes a build-host action. Diagnostics record the originating package, build purpose, operation, logical resource scope, bounds, and profile/target context. Delegation passes explicit capabilities and can never widen them.

The root invocation sets the [live network ceiling](scoped_execution.md#live-networking-in-a-build), and the parent decides per dependency registration whether to delegate it.

A parent can also [supply a filesystem for one dependency](scoped_execution.md#supplying-a-filesystem-to-a-child-build) at registration, including a restricted or virtual provider whose backing is invisible to the child. Alternate providers require explicitly supplied backing within the parent's grant; importing a real-filesystem API never grants host access or escapes a virtual view, and unsupported operations never open a host route.

In a staged Build, the invoker's grants authorize the root's restricted actions within their bounds, and each explicit delegation authorizes a dependency's use within its own bounds; a root grant never flows automatically to dependencies. The version 4 install/update flow keeps its lock-based review decisions ([restricted-build acceptance](../packages/acceptance.md#restricted-build-acceptance)).

Checking and audit never run an unaccepted restricted action just to see what it asks for: each Build stage or implementation is checked before its effects, and individual [launch paths](program_launch.md#grant-and-delegation) are checked at the call site. When further checking depends on an unapproved action, retain a pending review or incomplete audit until acceptance and grants allow continuation. Generated source then goes through normal checking and auditing—trusting a generator never makes its output trusted. Benign builds need no approval prompt, and unchanged accepted requests need no repeated approval.

These rules govern helper delegation and dependency scheduling without adding a recursive build API or letting one activation import another's build entry. The executor, not the program, enforces host confinement.

Build-time tests—including fixtures and selected providers—obey the same admission and attenuation rules. Finishing the build entry gives test roots no ambient host access, and restricted test requests go through install/update review before tests run. Tests may use delegated virtual services without restricted approval, but cannot swap them for live host backing. Runtime permissions and a child package's lock never act as build-test grants.

## Generated-source boundary

A generator may supply [Chi](../chi/chi.md) to the compiler library for
the receiving compilation. Freeze the input for admission and checking.
Apply the same ownership, visibility, dependency selection and review
rules to generated declarations as to authored declarations. Generated
input cannot extend the imports or grants of an already running stage.

A generator that emits source text writes ordinary files into whatever filesystem view its caller supplies. The Build plan provides the next stage's source view, which may mix handwritten and generated files. Generators need write access to their destination and can run either as Build helpers or as ordinary programs given the same backing.

For example, a generator can write `parser.omg` into the next stage's package root so a handwritten Product file imports it normally:

```omega
use parser.omg as parser;
```

At handoff, the driver freezes the selected view with its exact logical paths and bytes, whether backed by memory or disk, so later writes cannot alter that compilation's inputs. Writes outside the supplied view (including files exported to the host) contribute no source; writes inside it become ordinary files selected by normal roots and imports. [Validation subjects](validation_subjects.md) and [registered test discovery](testing.md#registration-and-discovery) apply to the selected package as usual.

The compiler checks handwritten and generated Product files together under the same [file identity and visibility rules](../language/modules.md#file-identity), so either can import the other by logical filename. Every file has one identity in its package and source context, and generating a file grants no extra access to other packages or runtime services. The Build activation keeps its own admitted code and imports throughout. A separately requested Build can also compile generated source if its invoker hands it the frozen view before compilation.

For an interpreted successor, the parent can designate any directory it holds as the [successor package root](declarations.md#successor-package-and-directories); a confined disk directory suffices.

Product checking may reuse valid prior work whenever checking the same frozen inputs yields the same result.

## Dependency handoff

Review compiles dependencies first. For each dependency in the reviewed closure, the consumer validates the compiler-issued record of the producer's frozen source view under its package identity and logical paths. That record commits to exact paths and contents, producing package and dependency closure, Build or Product purpose, execution profile, and target—keeping enough evidence to verify the handoff even when the producer generated no files.

The consumer checks that the view belongs to the expected dependency and review, rejecting missing inputs, duplicate file identities, foreign or root-self substitutions, and any mismatch in purpose, profile, target, or closure. Direct dependency and visibility rules govern every import. Consumption reads the retained snapshot without rerunning the generator or reopening a mutable output directory. A package cannot forge this review record from its own bytes, and the view itself grants no package admission or host authority.
