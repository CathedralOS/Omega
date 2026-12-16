# Compiler test inputs

Use these programs to exercise the [public compiler API](../README.md).
The directory names describe features. The test that opens a program
determines what gets checked.

- For source behavior, try [arithmetic](arithmetic), [borrows](borrows),
  [contracts](contracts), [layouts](layouts) or [proofs](proofs).
- For a build request, follow [Build](build), [packages](packages),
  [providers](providers) or [targets](targets).
- For a fact carried through compilation, follow [fact transport](fact_transport)
  to the [test harness](../fact_transport/main.rs). For example,
  [tier one](../fact_transport/tier1_core_invariants.rs) reads the
  [relational range program](fact_transport/tier1/relational_ranges.omg).

A typical case lives under `feature/pass`, `feature/fail` or `feature/run`.
See [running a fixture](../README.md#running-a-fixture) to find the owning
test. For command behavior, see [application inputs](../../../../application/tests/fixtures/README.md).
For a single check after lowering, see [checker inputs](../../source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/tests/fixtures/README.md).
