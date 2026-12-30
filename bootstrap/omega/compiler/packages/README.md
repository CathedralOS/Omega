# Package and Build inputs

[Compiler map](../README.md) · [Request entry](../../construct_omega.epsilon) · [Name resolution](../resolution/)

1. [lineage.epsilon](lineage.epsilon) implements BLAKE3-256 and compiler request v1 Phase 3 structured package lineage validation, shared key computation, and strict ordering.
2. [source_set.epsilon](source_set.epsilon) describes the files and package edges. [units.epsilon](units.epsilon) handles source units.
3. [Build evaluation](build/build.epsilon) selects dependencies, providers and optimization settings.
4. [Reachability](reachability/demand.epsilon) determines which dependency files to load. [Declaration demand](reachability/declaration_demand.epsilon) tracks referenced definitions within them.

[Validation subjects](../../../../wiki/spec/build/validation_subjects.md) defines what must be checked.

## Reloading a dependency

Indexing records the opening and closing braces of each deferred machine
body. A later header parse over the same immutable source checks the opening
coordinate and scans the recorded closing token. The initial scan handles
nesting, strings and comments. A request for the body still parses its
contents. [Body scan](../parser/parser.epsilon) · [Unit loader](units.epsilon)

Expanding a dependency can add nested states. The directory keeps the
original header range between consecutive units' `state_count` offsets
and the expanded range at `state_base` with length `state_len`. While
checking constants and data layouts, an evicted dependency can reload
its original header range. The loader checks the row count for the range
it selected. [Machine signature checking](../compilation/compile_units.epsilon)
requests full syntax so its labels always refer to expanded states.
[Public interface checks](../resolution/declarations.epsilon) can then
reload headers even for dependencies with nested states. The check uses
the original signature table to find each checked copy binder. It restores
the expanded parser, cached syntax and parameter mappings together before
assigning labels. Type applications and diagnostics survive that restore.
