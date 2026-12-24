# Checking Omega programs (Stage 0 check-light)

[Compiler map](../README.md) · [Name resolution](../resolution/) · [Alpha emission](../alpha/)

[OmegaScalarCompiler](../scalar_compilation.epsilon) performs Stage-0 check-light type, layout, resolution, and lowering validation before Alpha emission. Per [bootstrap/CONTRACT.md](../../../CONTRACT.md) and [bootstrap/omega/SUBSET.md](../../SUBSET.md), Stage 0 parses unmodified Omega contract/proof syntax (`requires`, `ensures`, `terminates`, domain qualifications, mathematical `let` definitions) without duplicating static proof, data-invariant, arithmetic-overflow, slice-bounds, termination, borrow-conflict, or call-write-history checkers — Stage 1 (`omega0`) enforces full Omega static proofs and borrow/move safety during self-compilation and negative testing.

| Question | Start here |
| --- | --- |
| Which calls and statement invocations are lowered? | [Ordinary calls](calls/ordinary_calls.epsilon), [statement calls](calls/statement_calls.epsilon), and [copy arguments](calls/copy_arguments.epsilon) |
| Which traits, fixtures, and copy parameters are admitted? | [Ordinary traits](contracts/ordinary_traits.epsilon), [fixture signatures](contracts/fixture_signatures.epsilon), and [copy parameters](contracts/copy_parameters.epsilon) |
| Which record extent domains and branch narrowing guards apply? | [Extent domains](bounds/sum_bounds.epsilon) and [branch control flow](bounds/branch_facts.epsilon) |
| Which integer carriers and arithmetic policies apply? | [Integer carriers](arithmetic/integer_carriers.epsilon) and [policies](arithmetic/policy_operators.epsilon) |
| Which cases, transitions, and fields does a pattern bind? | [Case matches](patterns/case_matches.epsilon), [transition blocks](patterns/transition_blocks.epsilon), [case patterns](patterns/case_patterns.epsilon), [case requirements](patterns/case_requirements.epsilon), and [record patterns](patterns/record_patterns.epsilon) |
| Which storage, slices, arrays, and loans are lowered? | [Stores](storage/stores.epsilon), [slices](storage/shared_slices.epsilon), [constant arrays](storage/constant_arrays.epsilon), [packed bytes](storage/packed_bytes.epsilon), [returned views](storage/returned_views.epsilon), [terminal loans](storage/terminal_loans.epsilon), and [terminal backing](storage/terminal_backing.epsilon) |
