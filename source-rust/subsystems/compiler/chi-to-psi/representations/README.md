# Chi-to-Psi Representations

Stage-independent representations shared across `chi-to-psi` lowering, checking, and publication:

- `lowered-program`: unsealed `Elaboration`, `MachineTables`, and `MachineSources` (`terminal-check-tables`).
- `lowered-source-publication`: designated operand and publication records issued by lowering.
- `checked-program`: sealed checker verdicts issued only by `01_lowered-program-to-checked-program`.
- `published-target-providers`: target-bound provider demand published for `psi-to-code`.
- `provider-choice-inputs`: provider selection inputs carried into publication.
- `evaluation-receipts`: source completion and compile-time evaluation receipts.
- `retained-product-selections`: retained product selection records.
