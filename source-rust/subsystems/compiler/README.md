# Compiler

[`compile(request)`](compiler.rs) compiles one program. The request names the requested output, and source and generated files arrive together for that run.

For identities, language operations and records shared by the stages, see the
[compiler foundations](foundation/README.md).

| Requested artifact | Input | Work |
| --- | --- | --- |
| Psi | Stage source | Check the source and return published Psi. |
| Interpreter runtime | Stage source or approved Psi, target and entry memory | Accept the selected entry and providers for the Psi interpreter. |
| Native image | Stage source and target | Publish Psi in memory and lower it for the target. |
| Native image | Approved Psi and target | Lower the supplied Psi for the target. |

The [source-to-chi pipeline](source-to-chi/source_to_chi.rs), [Chi](chi/), [chi-to-psi pipeline](chi-to-psi/chi_to_psi.rs), and [native pipeline](psi-to-code/psi_to_code.rs) meet at [Chi](chi/) and [Psi](psi/). For a source program, its checked output supplies the target's reachable provider choices, completed Build bindings and behavior exclusions accepted in that source stage. The host adds accepted package permissions and any reviewed deployment assumptions. For a saved program, the receiving host decodes the file and approves those exact bytes before setting up runtime providers or generating native code.

Each pipeline keeps its own [source-to-chi program forms](source-to-chi/representations/), [chi-to-psi program forms](chi-to-psi/representations/), or [native program forms](psi-to-code/representations/). The drivers pass a [published Psi program](psi/) in memory. `--emit-psi` tells the source side to save it to disk; a later run reopens and approves those bytes before using them.

An authored Build runs as a program. The package host supplies its files and grants. The source compiler resolves the selected Build stage, checks the invocation and publishes the checked program. Build execution runs it in the interpreter, handles its host calls and returns its plan. [Build source compilation](source-to-chi/driver/compile_build/compile_build.rs) · [Build execution](build/evaluation/evaluation.rs)

For a Product, planning turns the returned declaration and package graph into a compiler request. The source driver publishes Psi before target setup. Saved Psi enters at host approval and joins the same native driver. [Product inputs](build/planning/product/product.rs) · [Source compilation](source-to-chi/source_to_chi.rs) · [Saved and source native inputs](psi-to-code/driver/inputs/published_application.rs)

Source preparation occasionally needs a constant value or a compile-time call result. The source driver checks that smaller invocation, runs it in the Build interpreter and returns the value and evaluation record to the requesting stage. [Compile-time source work](source-to-chi/compile_time_invocations/)

Native image production compiles the entry body and any selected private or component bodies through one body driver. When the caller requests a validator, the driver keeps the originals needed to check the emitted objects. [Native body stages](psi-to-code/driver/register/compile_body.rs) · [Stage validators](psi-to-code/verification/stage_validators.rs)

## Verification placement

During compilation, each stage trusts its predecessor's output contract. The compiler checks source proofs, external inputs and installation rules at the boundaries below. Focused tests and requested validators check the compiler's own output. [Compiler rules](../../../AGENTS.md#conventions-and-workflow) · [Validator selection](../../../wiki/spec/build/command_line.md#independent-stage-validators)

| Boundary | What is checked |
| --- | --- |
| Source to published Psi | The lowered-form checker verifies the lowered program's proof requirements, and publication binds that verdict to the output. Correctness also requires lowering to preserve source meaning. [Source-to-Chi stages](source-to-chi/README.md) · [Chi-to-Psi stages](chi-to-psi/README.md) |
| Saved Psi and installed providers | The receiver decodes the file and checks host approval for the exact bytes and producer. Installation checks selected providers against host grants. The interpreter checks bounds, access and liveness at runtime. [Psi admission](../../../wiki/spec/terminal-psi/product.md#publication-and-separate-consumption) |
| Psi to a native image | The backend enforces target rules during emission. Backend tests run format checks, and a requested validator checks its documented property against retained inputs. Native/Psi agreement covers the compared executions and observations. [Native emission](../../../wiki/spec/build/machine_state_evidence.md#final-artifact-validation-placement) |
| Foreign packages and Build execution | The package host checks foreign dependency ownership and acceptance records, and confines Build services to their grants. [Package trust](../../../wiki/spec/packages/resolver_security.md#package-and-build-separation) |
