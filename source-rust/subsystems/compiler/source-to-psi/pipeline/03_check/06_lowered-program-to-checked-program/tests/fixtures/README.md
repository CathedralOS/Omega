# Inputs to the lowered program checker

These programs exercise the [checker](../../README.md). For example,
[recaptured_index](ownership/run/recaptured_index/main.omg) feeds
[storage observations](../../src/storage/places/observation_tests.rs).
[Address bounds](../../src/tests/domains/address_bounds.rs) compares
accepted and refused [transparent definitions](transparent_definition).

## Follow a verdict

| Question | Programs | Related Rust tests |
| --- | --- | --- |
| Is the call allowed? | [Calls](calls) and [requirements](required_floor) | [Call sites](../calls) and [contracts](../contracts) |
| Which storage remains live? | [Ownership](ownership) and [views](views) | [Transfers and cleanup](../ownership) |
| Is the value or proof valid? | [Indexed data](value_indexed_data) and [proofs](proofs) | [Construction](../data) and [proof obligations](../proofs) |
| Does the machine progress? | [Termination](termination) | [Control flow](../control_flow) |

Some tests construct a program inline. [Source handoff](../support/source_handoff.rs)
lets a test inspect the lowered program, change a fact and request a fresh
verdict. Find the test target in the [source compiler manifest](../../../../../Cargo.toml).
For example, [equation facts](../proofs/equation_facts.rs) runs with
`mbx test -p source-compiler --features test-support --test checking_equation_facts`.

[Compiler API inputs](../../../../../../tests/fixtures/README.md) · [CLI inputs](../../../../../../../../application/tests/fixtures/README.md)
