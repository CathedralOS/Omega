# Epsilon compiler tests

[Independent runs](../README.md) · [Epsilon compiler](../../../../bootstrap/epsilon/compiler/)

[compile_test.py](compile_test.py) runs the compiler checks. [composition.py](composition.py) assembles compiler and runtime sources in the order specified by their manifests.

| Inputs | Driver |
| --- | --- |
| [Lexing](lexing/) | [Scanner](lexer_scan_test.py) and [literal controls](literal_controls.py) |
| [Values](values/) | [Enums](enum_test.py) and [payloads](payload_sums_test.py) |
| [Storage](storage/) | [Indexed receivers](indexed_receivers_test.py) |
| [Programs](programs/) | [Compiled Omega](omega_compiled_test.py) and [large output](WIDE_OUTPUT.md) |

For deployment inputs start with the [compiler](deployment_compiler.py) or [evaluator](deployment_evaluator.py).
