# Independent bootstrap runs

[Bootstrap tests](../README.md) · [Compiler under test](../../../bootstrap/omega/compiler/) · [Run records](WHOLE_REQUEST.md)

## Trace the hosted Omega build

1. [construct.py](construct.py) captures the ordinary [Omega application](../../../source/application/) and its package edges. The Build entry selects `product.omg`.
2. [deployment_origins.py](deployment_origins.py) checks the files of a pinned revision. [whole_request.py](whole_request.py) prepares the evaluator and compiler inputs.
3. [replay_hosted_build.py](replay_hosted_build.py) compares Build selections. The [hosted observers](hosted/) inspect the results. A matching plan still needs Product compilation and execution.

Capture the current checkout from the repository root.

```sh
python3 tests/bootstrap/independent/construct.py --with-build-sources --input build/omega-input/product.bin
python3 -m unittest discover -s tests/bootstrap/independent -p test_construct.py
```

## Follow a particular stage

| Subject | Entry |
| --- | --- |
| Native Gamma and its successors | [Native compiler](native/source_test.py) and [successor runs](native/successor_test.py) |
| Delta syntax and literal compilation | [Syntax](delta/delta_syntax.py) and [literal compiler](delta/delta_literal_compiler.py) |
| Epsilon programs | [Compiler tests](epsilon/README.md) |
| Omega language rules | [Case runner](cases/compiler_cases.py) and [source cases](../../fixtures/bootstrap/compiler_cases/) |
| Service grants and effects | [Process domain](services/process_domain.py) and [service reach](services/service_reach.py) |
| Product and regression inputs | [Wire decoder](product/product_wire.py), [request clearing](product/request_clear.py) and [streaming parser](product/streaming_parse.py) |

[Fixtures](fixtures/) supply isolated inputs for these runs.
