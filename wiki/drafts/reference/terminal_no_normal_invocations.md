# Ordinary invocations without normal completion

An ordinary call whose callee never returns normally still runs normal call
entry. `InvokeNoNormal` records the exact callee, scalar and erased arguments,
structural arguments, ownership transfers, requirement checks, and crash
continuations, with its own invocation ID distinct from operation and
external-completion IDs. The canonical reader reconstructs the callee's control
graph and rejects this terminator if the callee can return normally, is missing,
or is ambiguous.

The caller stays paused in its activation. This edge produces no return value,
normal successor, normal cleanup, loan restoration, or permission to abandon
resources; callee crashes follow the recorded crash edges. Never returning
normally neither proves termination nor lets the caller drop remaining live
resources. The callee keeps its declared return type and ABI — including any
hidden return buffer — though the caller never reads a semantic result from it.
If the interpreter ever sees a normal return here, it rejects the run as
malformed.

This implementation note covers the reference compiler. The ratified
[call and outcome contract](../../spec/terminal-psi/calls_and_outcomes.md)
governs call entry, crash handling, caller suspension, and resource ownership;
this terminator preserves those rules without adding any new source promise.

The type lives in
[Terminal control flow](../../../omega-rust/psi/compilation/representations/terminal-psi/src/terminal_module/control_flow/termination.rs),
with its wire tag in
[encoding](../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md).
