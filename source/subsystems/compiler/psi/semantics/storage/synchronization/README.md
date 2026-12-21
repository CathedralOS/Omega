# Synchronization

Omega's synchronization verifier uses the data-first linear-token and Token-Wait DAG model, matching the [Rust counterpart](../../../../../../../source-rust/subsystems/compiler/psi/semantics/src/storage/synchronization/synchronization.rs) and the [concurrency specification](../../../../../../../wiki/spec/language/concurrency.md#synchronization-and-deadlock-freedom).

- [model/token_wait.omg](model/token_wait.omg): `PlacePath` `may_overlap` / `must_equal` identity, linear-token rules (recoverable crash, unranked back-edge, token escape, masked blocking), and directional Token-Wait DAG acyclicity over `Guard`, `Obligation`, `ChannelSender`, `ChannelReceiver`, `Permit`, and `InterruptMaskGuard`.
- [model/sync_model.omg](model/sync_model.omg): supporting synchronization graph and wait-discharge tables.
- [linear/verdict.omg](linear/verdict.omg) and [linear/linear.omg](linear/linear.omg): closed synchronization scopes (`SCOPE_OPEN_INTERFACE` / `SCOPE_EXECUTABLE`), `PrivateWaitFailure` verdicts, entry-input root masking in executable scope, readiness continuation validation, and `verify_token_summary`.

[Psi semantics](../../README.md) · [Compiler](../../../../README.md)
