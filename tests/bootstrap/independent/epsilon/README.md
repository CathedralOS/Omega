# Epsilon compiler tests

[Independent runs](../README.md) · [Epsilon compiler](../../../../bootstrap/epsilon/compiler/)

[compile_test/](compile_test/) runs the compiler checks. [common/](common/) and [composition_cli/](composition_cli/) assemble compiler and runtime sources in the order specified by their manifests.

| Inputs | Driver |
| --- | --- |
| [Lexing](lexing/) | [Scanner](lexer_scan_test/) and [literal controls](literal_controls/) |
| [Values](values/) | [Enums](enum_test/) and [payloads](payload_sums_test/) |
| [Storage](storage/) | [Indexed receivers](indexed_receivers_test/) |
| [Programs](programs/) | [Compiled Omega](omega_compiled_test/) and [large output](WIDE_OUTPUT.md) ([CLI](wide_output/)) |

For deployment inputs start with the [compiler](deployment_compiler/) or [evaluator](deployment_evaluator/).
