# Bootstrap tests

[Language implementations](../../bootstrap/README.md) · [Artifact checks](../../tools/bootstrap/README.md) · [Recorded runs](../../wiki/development/bootstrap/README.md)

Start with [route.py](route.py) to plan or run a route. For a cold build from the admitted inputs, use the [Linux launcher](linux_x86_64/README.md).

| What to check | Where to start |
| --- | --- |
| Seed, tape and language handoffs | [Interpreted gates](interpreted/) |
| The same program on different implementations | [Conformance inputs](conformance/README.md) |
| Compiled stages and the hosted Omega product | [Independent runs](independent/README.md) |
| The compiler and evaluator on different hosts | [Gamma host matrix](gamma_host_matrix.py) |
| Optional proof experiments | [Proofs](proofs/README.md) |

From the repository root, run the route tests without building a compiler.

```sh
python3 -m unittest discover -s tests/bootstrap -p test_route.py
```

[compiled.py](compiled.py) supplies shared execution helpers. [compiled_vm](compiled_vm/) holds the reference implementations used in comparisons.
