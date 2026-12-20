# Epsilon compiler tests

[Independent runs](../README.md) · [Epsilon compiler](../../../../bootstrap/epsilon/compiler/)

[compile_test/](compile_test/) ([compile_test.py](compile_test.py)) runs the compiler checks. [common/](common/) and [composition_cli/](composition_cli/) ([composition.py](composition.py)) assemble compiler and runtime sources in the order specified by their manifests.

| Inputs | Driver |
| --- | --- |
| [Lexing](lexing/) | [Scanner](lexer_scan_test/) ([Python](lexer_scan_test.py)) and [literal controls](literal_controls/) ([Python](literal_controls.py)) |
| [Values](values/) | [Enums](enum_test/) ([Python](enum_test.py)) and [payloads](payload_sums_test/) |
| [Storage](storage/) | [Indexed receivers](indexed_receivers_test/) |
| [Programs](programs/) | [Compiled Omega](omega_compiled_test/) ([Python](omega_compiled_test.py)) and [large output](WIDE_OUTPUT.md) ([CLI](wide_output/)) |

For deployment inputs start with the [compiler](deployment_compiler/) ([Python](deployment_compiler.py)) or [evaluator](deployment_evaluator/) ([Python](deployment_evaluator.py)).
