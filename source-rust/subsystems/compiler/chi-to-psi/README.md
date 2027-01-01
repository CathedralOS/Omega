# Chi to Psi (`chi-to-psi/`)

Target-neutral lowering, sole lowered-form soundness checking, and portable
Terminal Psi publication from admitted Chi (`chi/`).

- [`chi_to_psi.rs`](chi_to_psi.rs): public facade for `chi-to-psi` checking and publication.
- [`pipeline/`](pipeline/README.md): numbered transformation stages from admitted Chi through checked Psi publication.
- [`representations/`](representations/README.md): stage-independent handoff representations (`lowered-program`, `checked-program`, `lowered-source-publication`, `published-target-providers`, `provider-choice-inputs`, `evaluation-receipts`, `retained-product-selections`).
