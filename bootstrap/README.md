# Build Omega from the seed

The [Alpha VM](alpha/SEMANTICS.md) runs a [1,773-byte Beta assembler](beta/AUDIT.md).
Those are the two admitted binary inputs for a given host. Inspect the VM for
[Linux x86-64, macOS ARM64 or Windows x64](alpha/README.md) and the instruction
audit of the Beta tape first. Rebuilding Beta checks reproducibility.
The original Beta tape still needs that independent audit.

## Run the compiled chain

On Linux x86-64, start at the repository root with an installed Omega CLI
and a fresh output directory on an executable filesystem. Build the
[route runner](../tests/bootstrap/route/cli/build.omg) once. Choose either
command below. The native command completes. The current Alpha command
reproduces the [tape size refusal](../wiki/development/bootstrap/current-construction.md#alpha-tape-budget).

```sh
export OMEGA_REPO_ROOT="$PWD"
work=$(mktemp -d)
omega build --build-dir "$work/cli" tests/bootstrap/route/cli/build.omg
route="$work/cli/omega-program"

"$route" "$work/native" --gamma native --delta native --epsilon native --case omega-constructor --profile construction --seconds 7200
"$route" "$work/alpha" --gamma alpha --delta alpha --epsilon alpha --case omega-constructor --profile construction --seconds 7200
```

Each run starts cold. The [Linux launcher](../tests/bootstrap/linux_x86_64/README.md)
embeds the Alpha and Beta inputs. The launcher, kernel and installed CLI used
to build the runner are host dependencies. The runner frames requests,
launches programs and records results. Inspect `result.json` in each output
directory for stage timings, digests and the last completed step.

## Follow the bytes

Lines count newlines in the Linux source inputs for the
[measured revision](../wiki/development/bootstrap/current-construction.md).
The counts include shared files in each assembled input.

| Input | Lines | What it produces |
| --- | ---: | --- |
| [Alpha VM](alpha/alpha_x64_linux.s) | 406 | Executes the admitted Beta tape |
| [Beta assembler](beta/beta_compiler.beta) | 383 | Rebuilds itself, then assembles the Gamma evaluator |
| [Gamma evaluator](gamma/interpreter/gamma_evaluator.beta) | 1,662 | Runs the Gamma compiler on its own source |
| [Gamma compiler](gamma/compiler/) | 1,006 Alpha or 1,204 Linux | Rebuilds twice, then compiles Delta and the Gamma emitted by Delta |
| [Delta compiler](delta/compiler/) | 3,413 | Translates the Epsilon compiler and its output into Gamma |
| [Epsilon compiler](epsilon/compiler/) | 14,162 | Translates the Omega bootstrap compiler to Delta |
| [Omega bootstrap compiler](omega/) | 67,268 | Compiles a one-machine Omega package to Alpha |

Each selector chooses how to run the program at that rung. The Alpha route
executes generated tapes on the VM. The native route uses the Linux backend
for speed. The native constructor emits a 22-byte Alpha program which the
seed runs to exit 42. The pure Alpha route reaches the same Gamma source,
but the constructor itself exceeds the seed's 16 MiB tape container. [Other routes](../wiki/development/bootstrap/README.md)
run the Gamma, Delta or Epsilon interpreter to cross-check the compiled paths.

**Product self-hosting remains open.** The bootstrap compiler must still
build the [ordinary CLI](../source/application/product.omg) for Alpha.
That CLI must then rebuild the same product reproducibly and pass acceptance
and refusal tests. See the [construction contract](CONTRACT.md),
[retention criteria](MINIMIZATION.md), [test map](../tests/bootstrap/README.md)
and [artifact checks](../tools/bootstrap/README.md).
