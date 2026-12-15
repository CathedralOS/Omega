# Building Omega from the seed

Follow the program each stage can build or run.

[Alpha VM](alpha/) → [Beta assembler](beta/) → [Gamma](gamma/) → [Delta](delta/) → [Epsilon](epsilon/) → [Omega bootstrap compiler](omega/) → [Omega CLI](../source/application/)

**The last step is open.** The bootstrap compiler can compile a subset of
Omega. The goal is for the regular CLI to compile its own sources for Alpha
using the same frontend and Psi pipeline as its other targets.

| Start here | Follow |
| --- | --- |
| Trace a language | Open its folder, then choose its interpreter or compiler. |
| Inspect the trusted inputs | [Alpha semantics](alpha/SEMANTICS.md) and [Beta tape audit](beta/AUDIT.md) |
| Run a check | [Bootstrap tests](../tests/bootstrap/README.md) and [artifact checks](../tools/bootstrap/README.md) |
| Verify a claim | [Contract](CONTRACT.md), [tested routes](../wiki/development/bootstrap/README.md) and [open work](../TASKS_BOOTSTRAP.md) |
| Change a stage | [Design and retention criteria](MINIMIZATION.md) |

## Execution choices

Every tested route starts with the [Alpha VM](alpha/README.md) and the
separately admitted [Beta compiler tape](beta/AUDIT.md). Beta reproduces its
own tape and compiles the Beta-written Gamma interpreter. From Gamma onward,
choose how to run a program at each rung.

| Language | Interpret | Compile to Alpha tape | Compile to native Linux x86-64 |
| --- | --- | --- | --- |
| [Gamma](gamma/README.md) | Beta-written interpreter on Alpha | Shared Gamma compiler, Alpha backend | Same compiler, Linux backend |
| [Delta](delta/README.md) | Gamma-written interpreter executes checked Delta | Emit Gamma and compile to Alpha | Emit Gamma and compile to Linux |
| [Epsilon](epsilon/README.md) | Delta-written evaluator | Emit Delta, then Gamma, then Alpha | Emit Delta, then Gamma, then Linux |

Delta also has a route that translates the program to Gamma and runs the
Gamma interpreter on it. That route exercises the Delta compiler. The direct
Delta interpreter reads the checked Delta expressions itself.

Each row describes the **program being run**. The compiler's own host is a
separate choice. For example, a Gamma compiler running on Linux can emit Alpha
tape. A language's directory holds its implementations once, including those
shared by multiple outcomes.
