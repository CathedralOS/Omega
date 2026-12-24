# Inferred record constructor index

Passing a `Token<SEVEN>` lets the compiler infer the record constant `Setting`
from the requirement `Item == Token<Setting>`. The [root program](main.omg)
and the [local copy](local/main.omg) both read `Setting.minimum`. They exit
zero when that field is 7 and trap on any other result.
[Structural type equations and inference](../../../../wiki/spec/language/generics.md#structural-type-equations-and-inference)

The [invalid call](invalid_local/main.omg) supplies `EIGHT` explicitly while
passing the same `Token<SEVEN>`. It must reject with
`has conflicting constructor constants`.

Run all three projects with
`./target/release/xtask sample-gate --filter samples/spec/language/inferred_record_equation_call`.
[Earlier placement tests and Linux x86-64 execution records](https://github.com/CathedralOS/Omega/blob/e0f13131a2acdbfb30c017e3be47d9c7b61b586e/samples/spec/language/inferred_record_equation_call/README.md)
