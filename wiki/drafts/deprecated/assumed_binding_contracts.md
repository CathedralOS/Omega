# Migrating assumed binding contracts

`Build::assume_binding_contract` has been removed. Select an implementation that satisfies what the caller requires, or write a checked adapter that bridges the gap. If an adapter calls an implementation with stricter input requirements, it must prove them before the call. If it promises a narrower result, it must prove that result on every normal return.

The input-domain example accepts any index, checks its bounds, and performs the array lookup only on the valid branch. The result-bound example provides a wrapper that proves the bound its caller needs. [Input domain](../../../samples/cli/facts/extended/checked_provider_input_domain/direct/main.omg) · [Result bound](../../../samples/cli/facts/extended/checked_provider_result_bound/direct/main.omg)

Delete version 4 assumed-binding rows when migrating a lock; the current lock reader rejects them. Native address formation still requires its own Product and dependency permissions, and issuer-controlled qualifications still go through their declared issuance routes. [Current provider rules](../resources/native_borrows.md#provider-contracts-and-migration) · [Lock migration](../packages/locks.md)

[Historical version 4 design](https://github.com/CathedralOS/Omega/blob/3f94bb48575/wiki/spec/build/assumed_binding_contracts.md)
