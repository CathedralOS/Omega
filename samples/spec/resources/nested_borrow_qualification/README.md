# Nested borrowed qualification

The local program borrows a four-word array through two record fields,
`Attributes.name` and `Name.words`. The words reference carries the
`Terminated` qualification, which guarantees that word 3 is zero. The public
`consume` machine can therefore pass that word to `final_word`, whose contract
requires zero. [Qualified program](local/main.omg)

The negative program stores the same four words through an ordinary array
reference. The public consumer must work for every caller, so the compiler
rejects the call to `final_word` with `cannot prove requires contract`. A
private consumer can infer facts from known callers.
[Unqualified program](invalid_local/main.omg) · [Private entry inference](../../../../wiki/spec/language/state_contracts.md#private-entry-inference)

The positive program also reads the neighboring words through the nested
references and checks for 11, 23 and 37. An incorrect address or element offset
can therefore fail at runtime even if the last word happens to read as zero.
A successful run returns unit in Psi and exits with status 0 natively.

From the repository root, run both programs on Linux x86-64.

```sh
mbx xtask sample-gate --target linux_x86_64 --filter samples/spec/resources/nested_borrow_qualification
```

The original suite paired qualified and unqualified inputs in nine places,
using a local, a field, a parameter, a call result, a match join, a named
constant, a nested machine, another machine and a target-specific
implementation. The match-join program exercises both choices and checks
distinct neighboring values to detect selection of the wrong backing array.
[Original 18 programs](https://github.com/CathedralOS/Omega/tree/2892001cb496713bcea5f6cf121d5c6324d7fdd5/samples/cli/facts/core/nested_borrow_qualification) · [Historical host runs](https://github.com/CathedralOS/Omega/pull/1880)
