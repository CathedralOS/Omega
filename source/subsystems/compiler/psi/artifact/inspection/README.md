# Inspect a saved Psi supplier

Add this source package with the host's `OsPageMemory` service and
`use {psi}/inspect.omg;`. Pass the complete saved bytes, an input byte
ceiling and a work budget to `|inspect|::inspect_component`. The package
uses the module reader and derives the artifact identity from the saved
module. It needs neither the producer's Build nor an interpreter instance.

On `Ready`, the component owns the exported text and indexes. The caller
can immediately reuse the input. Borrow the component while inspecting
it and call `|inspect|::release(move component)` once when finished.
Invalid input, an exhausted limit and unavailable storage are distinct
outcomes. No partial description escapes a failed inspection.

- Enumerate positions below `export_count` with `export_at`. An entry
  program can have private provider candidates and zero exports.
- Use `unique_export` with the full declaration and application bytes.
  Multiple suppliers for the same pair produce `Ambiguous`.
- Each export gives an action count. Use `action_at` with the export
  position and zero-based method position in declaration order.
  Out-of-range positions give `Missing`. Each action includes the owner,
  name, parameter count, result presence and an identity scoped to these
  artifact bytes and the declared signature.

This first projection does not expose individual parameter types, result
types, effects or retained reflection schemas. A description grants no
invocation, binding or installation authority. A host must separately
check the complete contract and permissions before running guest code.
