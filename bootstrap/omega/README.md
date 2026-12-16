# Building Omega

[Bootstrap stages](../README.md) · [Previous stage — Epsilon](../epsilon/README.md) · [Next — the Omega application](../../source/application/README.md)

Start at [construct_omega.epsilon](construct_omega.epsilon). It reads the
source bundle and calls the [Epsilon-written bootstrap compiler](compiler/README.md).
That compiler can emit Alpha bytecode for a [subset of Omega](SUBSET.md).

## What must build

1. The bootstrap compiler builds [source/application/build.omg](../../source/application/build.omg).
   Its [product.omg](../../source/application/product.omg) selects the real CLI and compiler packages.
2. Run this compiler on the [Alpha VM](../alpha/README.md) and build the same product for `alpha_bootstrap`.
   The [product compiler](../../source/subsystems/compiler/README.md) must use its shared frontend and Psi lowering.
3. Repeat the build with the same inputs and optimization rules, compare the emitted bytes and run the same programs with both generations.

## Where the chain stops

The [hosted Build replay](../../tests/bootstrap/independent/WHOLE_REQUEST.md#replay-the-selected-hosted-build)
resolved the Build graph on macOS ARM64. Compiling the full product from the
seed remains open. The hosted product can emit [Alpha tapes from scalar Psi](../../source/subsystems/compiler/psi-to-code/targets/isa-alpha/README.md).
Compiling the CLI itself still requires package builds, richer values and
runtime services. Earlier self-rebuilds used a separate application and only
established reproducibility for that application.

[Open work](../../TASKS_BOOTSTRAP.md#interpreted-variant-and-omega-self-hosting) · [Acceptance criteria](../CONTRACT.md)
