# Omega compiler written in Epsilon

[Building Omega](../README.md) · [Language subset](../SUBSET.md) · [Product compiler](../../../source/subsystems/compiler/README.md)

Start at [Main::main](../construct_omega.epsilon). The entry reads a bundle
of Omega sources. [OmegaScalarCompiler](scalar_compilation.epsilon) checks
the supported subset and emits an executable Alpha tape.

| Follow the data | First file |
| --- | --- |
| Read a request and report its result | [Request](request/request_and_utf8.epsilon) and [outcome](request/outcome.epsilon) |
| Select packages and Build inputs | [Source set](packages/source_set.epsilon) and [package map](packages/README.md) |
| Read tokens and parse declarations | [Scanner](source-to-tokens/scan.epsilon), [unit sets](parser/unit_set.epsilon), [grammar](parser/parser.epsilon), and [AST helpers](parser/ast_helpers.epsilon) |
| Resolve names, imports and providers | [Declarations](resolution/declarations.epsilon) and [services](resolution/services/) |
| Check the program | [Compiler state](scalar_compilation.epsilon), [unit compilation](compilation/compile_units.epsilon), and [checking by responsibility](checking/README.md) |
| Produce Alpha bytecode | [Tape encoder](alpha/tape.epsilon), [control flow](alpha/control/), and [values](alpha/values/) |

The [shared records](representations.epsilon) cross these stages.
[omega_compiler.epsilon.sources](omega_compiler.epsilon.sources) orders all
members and binds their sizes and digests. The path order in the manifest
determines the packed source.

[Implementation details](REFERENCE.md) · [Executable tests](../../../tests/bootstrap/interpreted/omega-executable/) · [Hosted input](../../../tests/bootstrap/independent/)
