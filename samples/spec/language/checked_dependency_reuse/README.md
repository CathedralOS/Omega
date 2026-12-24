# Checked dependency reuse

The application calls three machines in a separately checked package. It
borrows a field through `project`, subtracts 19 from the result of
`count(19)`, and calls a machine whose entry condition uses the dependency’s
`equal` predicate. It exits zero after checking the borrowed field still
holds 19 and the difference is zero.

The caller can prove that subtraction because `count` publishes
`ensures result == value`. Removing that guarantee leaves the implementation
and its runtime result unchanged, but the caller then lacks the lower bound
it needs for unsigned subtraction. The CLI test exercises both contracts.
[Verification-unit boundary](../../../../wiki/spec/language/state_contracts.md#verification-unit-boundary)

```sh
./target/release/xtask sample-gate --filter samples/spec/language/checked_dependency_reuse
```
