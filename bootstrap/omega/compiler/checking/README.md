# Checking Omega programs

[Compiler map](../README.md) · [Name resolution](../resolution/) · [Alpha emission](../alpha/)

[OmegaScalarCompiler](../scalar_compilation.epsilon) records checked facts before emission. Follow the question the checker needs to answer.

| Question | Start here |
| --- | --- |
| Which calls and effects are permitted? | [Calls](calls/ordinary_calls.epsilon) and [effects](calls/call_effects.epsilon) |
| What must hold on entry or return? | [Entry requirements](contracts/entry_bounds.epsilon), [scalar difference constraints](contracts/diff_normalizer.epsilon) and [result contracts](contracts/result_contracts.epsilon) |
| Which values does this branch allow? | [Branch facts](bounds/branch_facts.epsilon) and [guards](bounds/guard_comparisons.epsilon) |
| Can this integer operation be represented? | [Arithmetic](arithmetic/exact_arithmetic.epsilon) and [policies](arithmetic/policy_operators.epsilon) |
| Which cases and fields does a pattern bind? | [Case matches](patterns/case_matches.epsilon) and [record patterns](patterns/record_patterns.epsilon) |
| Which storage can be read or changed? | [Stores](storage/stores.epsilon), [slices](storage/shared_slices.epsilon) and [loans](storage/terminal_loans.epsilon) |
