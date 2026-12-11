# case_payload_atomic

An atomic cell as a case payload mutates through the shared sum borrow:
`choice.counter.fetch_add` under `requires choice in Choice::Cell` — case
selection lends the original atomic cell, not a copy of its bits;
`ensures result in Choice::Cell` carries the domain into callers.

The sample returns normally when the two increments observe 3 and 8 and
the final load observes 16. Any other result traps. The sample gate checks
the expected exit in native and Psi execution.
