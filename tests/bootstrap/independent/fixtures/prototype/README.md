# Fixed language test inputs

The [import cases](../../cases/directory_names/main.omg) and [conformance harness](../../../lib/compiled/) test specific record layouts, bounds and byte operations. These fixtures supply input programs independently of the current product layout.

The character, digit, source access and reference traversal cases use the corresponding declarations from [the recorded source revision](https://github.com/CathedralOS/Omega/tree/e4cee53018c/_recycling/source-alpha-prototype/subsystems/compiler/source_to_psi). The harness combines these declarations into a single unit, so the fixtures use local names and current binding syntax. The path and slice cases exercise borrowed bytes and nested helpers. None of these fixtures is a bootstrap stage.

[request.omg](request.omg) preserves the [former request buffer](https://github.com/CathedralOS/Omega/blob/0a68719dfc5a349739c3e8ac75c391e318ba9965/source/application/ocreq/request.omg) for the staging and clearing tests.
