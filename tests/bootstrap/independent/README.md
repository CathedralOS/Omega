# Independent bootstrap runs

[Bootstrap tests](../README.md) · [Compiler under test](../../../bootstrap/omega/compiler/) · [Run records](WHOLE_REQUEST.md)

## Trace the hosted Omega build

1. [construct.py](construct.py) (and its native Omega library/CLI under [construct/](construct/)) captures the ordinary [Omega application](../../../source/application/) and its package edges. The Build entry selects `product.omg`.
2. [deployment_origins.py](deployment_origins.py) (paired with [deployment_origins/](deployment_origins/)) checks the files of a pinned revision. [whole_request.py](whole_request.py) (paired with [whole_request/](whole_request/)) prepares the evaluator and compiler inputs.
3. [replay_hosted_build/](replay_hosted_build/) compares Build selections. The [hosted observers](hosted/) (`hosted/hosted_build_stage/cli`, `hosted/hosted_requests/cli`, `hosted/test_group_join/cli`) inspect the results. A matching plan still needs Product compilation and execution.

Capture the current checkout and run the Omega construct & hosted tests from the repository root.

```sh
omega run --tests tests/bootstrap/independent/construct/lib/build.omg
omega build tests/bootstrap/independent/construct/cli/build.omg --output build/construct-cli
omega build tests/bootstrap/independent/construct/tests_cli/build.omg --output build/construct-tests
omega build tests/bootstrap/independent/hosted/tests_cli/build.omg --output build/hosted-tests
```

## Refresh the compiler's Product registrations

[hosted-product.sources](hosted-product.sources) records the application,
package roots and Product edges from the ordinary Linux Build observer.
The observer runs only when refreshing or comparing a snapshot. Bootstrap
reads the reviewed rows directly. The implicit core, system role and private
preparing Build registrations remain in `HOSTED_INPUTS` in [construct.py](construct.py).

Admission checks the captured request against the application and its
declared path dependencies. When a Build changes those dependencies, refresh
the registrations in the same change. To reproduce the check locally, run

```sh
(cd tests/bootstrap/independent && python3 -B -S -m unittest test_construct.ConstructionInputTests.test_compiler_input_uses_the_hosted_application_and_its_build)
```

From the repository root, run the observer on the complete source tree.
Use a separate output directory so a failed observation leaves the pinned
graph intact.

```sh
mbx build --release -p package-manager --example bootstrap-hosted-build
work=$(mktemp -d)
observer="${CARGO_TARGET_DIR:-target}/release/examples/bootstrap-hosted-build"
OMEGA_LIBRARY_ROOT="$PWD/source/library" "$observer" "$PWD" "$work/build" > "$work/plan.tsv" &&
  grep -E '^(application|package|edge)[[:space:]]' "$work/plan.tsv" > "$work/hosted-product.sources"
diff -u tests/bootstrap/independent/hosted-product.sources "$work/hosted-product.sources"
```

Review changed requesters and suppliers against their Build definitions.
For intended changes, copy the new rows and rerun the capture checks.

```sh
cp "$work/hosted-product.sources" tests/bootstrap/independent/hosted-product.sources
omega run --tests tests/bootstrap/independent/construct/lib/build.omg
omega build tests/bootstrap/independent/construct/tests_cli/build.omg --build-dir build/construct-tests
./build/construct-tests/omega-program
```

The capture assigns ordinal zero to the application and preserves plan
order for other observed packages. The core follows them. Revision replay
reads the graph from the selected commit, including the original ordering
of deployments which predate this file. The [hosted replay](WHOLE_REQUEST.md)
compares the evaluated plan against the encoded packet.

## Probe compiler package closures

Build the native Epsilon constructor once on Linux x86-64 with a release
`xtask` available. `--case omega-constructor` selects bounded live-pair
storage (`--live-pairs`, overridable with `--cumulative-pairs`) so large
multi-hundred-unit closures do not exhaust the evaluator's cumulative
allocation budget. When Gamma and Epsilon both run natively with the
construction profile, this case and `--expect-omega-exit` use the
[256 MiB Linux image publisher](native/linux_image_compiler.py) for the
constructor executable. The compiler that builds the publisher reserves
the larger buffer. The publisher raises the image limit while preserving
the ordinary input and output limits of the constructor itself. Reuse
the executable for each [probe](closure_probe.py).

```sh
python3 tests/bootstrap/route.py build/closure-route --gamma native --delta native --epsilon native --case omega-constructor --seconds 1200
python3 tests/bootstrap/independent/closure_probe.py --constructor build/closure-route/subject.elf --seconds 1800
```

Repeat `--package` to select rungs, for example `--package source-text
--package native_layouts`. Each v1 packet includes a small caller and the
selected package's transitive hosted dependencies in first-visit order.
The standalone request and all rungs from `bound-framed-machine` onward
include the implicitly imported bundled core.
The probe reads unmodified working files, excluding Build and `*_test.omg`
units. Counts include the caller. This measures source construction only.

The `standalone_request` caller checks the structure of the
[pinned OCREQ V1 request](../interpreted/omega-request/request.bin) for
one application package targeting Alpha. It checks the subject commitment
using the bundled core, flips the last commitment byte and checks the exact
mismatch offset. It restores that byte, changes the fourth magic byte,
and passes the decoder's rejection to the OCOUT encoder. The caller checks
the reported coordinate and all 40 response bytes, including the reserved
bytes. Run it alone with `--package standalone_request`.

The `isa-alpha` caller checks the return opcode and calls the production
entry stub encoder. It checks refusals for an invalid address and a short
buffer, then verifies the reported length, register setup, call target bytes
and halt instruction for a valid stub.

The `wire` caller imports Psi operation evidence across a package boundary.
It records operation 64, reads the second dense word as `OperationWord` and
checks the owner, presence and seal masks, and work charged. Run it alone
with `--package wire`.

The `lowered-program` caller exercises `lowered_program_names`. It stores a
name at a nonzero byte offset, checks that an overfull write fails without
changing the slab, and renders a formal from the stored span. Run it with
`--package lowered-program --seconds 420`.

The `source-to-psi` caller parses `machine answer() -> u8 { 42u8 }` with
`parse_scalar_page`, the entry the Alpha request driver uses for the root
file and its imports. It requires `ParseResult::Complete`. This exercises
lexing and parsing only. The `alpha_entry` caller reads the completion
constant. Neither caller invokes the compiler request handler. Allow time
for the large dependency closures with `--package source-to-psi --package
alpha_entry --seconds 1800`.

A pass requires a nonempty tape, exit 42 and empty output streams. The probe
exits 1 if any rung fails. Compiler exits 1, 2 and 3 indicate invalid input,
unsupported constructs and capacity or framing failures respectively.
The histogram counts only reported absolute arena byte offsets, including
zero. A dash means no coordinate was supplied or no source matched it.
Adjacent files share a boundary, so both can appear at the same offset.
The bytes column counts the entire request. The native construction adapter accepts
up to 128 MiB of input. A host exit such as 253 for an oversized request
precedes the Epsilon observation and contributes no offset.

## Follow a particular stage

| Subject | Entry |
| --- | --- |
| Native Gamma and its successors | [Native compiler](native/source_test.py) and [successor runs](native/successor_test/cli/) |
| Delta syntax and literal compilation | [Syntax](delta/delta_syntax/) and [literal compiler](delta/delta_literal_compiler/) ([Python](delta/delta_literal_compiler.py)) |
| Epsilon programs | [Compiler tests](epsilon/README.md) |
| Omega language rules | [Case runner](cases/compiler_cases.py), [Omega case library](cases/compiler_cases/), suite runners (`cases/<suite>/`), and [source cases](../../fixtures/bootstrap/compiler_cases/) |
| Service grants and effects | [Process domain](services/process_domain.py) and [service reach](services/service_reach.py) |
| Product and regression inputs | [Wire decoder](product/product_wire.py), [request clearing](product/request_clear/) and [streaming parser](product/streaming_parse/) |

[Fixtures](fixtures/) supply isolated inputs for these runs.
