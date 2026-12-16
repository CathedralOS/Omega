# Live extent authority

This runtime owner conserves concrete storage authority across issuance and
borrowing. Failures return the unconsumed carrier. It owns mutable
activation-claim ledgers and provider root grants.

Extent coordinates and rights come from `extent-contracts`. Static bound laws
come from Terminal Psi's `resource-bounds` contract. Neither dependency issues live authority. The
compiler uses those smaller owners without importing this runtime ledger.
