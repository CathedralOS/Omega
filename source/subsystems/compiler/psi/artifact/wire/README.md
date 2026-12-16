# Psi artifact wire format

[Loading and sections](loading_and_sections.omg) reads the envelope.
[Verification](verification.omg) is the entry for checking its contents.
For an inspection command, follow the [module reader](../codec/inspection/module_inspection.omg)
back to the [hosted handler](../../../../../application/commands/inspect/inspect.omg).

- [Sections](codecs/sections) groups the catalogs for calls, contracts and structure with their tests.
- [Codecs](codecs) groups the actual record operations by the kind of value being transported. Start at the [semantic prefix](codecs/values/semantic_prefix.omg) for module identity or at [machine bodies](codecs/machines/scalar_machine_body.omg) for instructions.
- [Layout](codecs/layout) describes the target. [Verification helpers](verification) check ordering, operation evidence and validity.
- [Observation profiles](observation_profile.omg) describe measured execution.

[Psi semantics](../../semantics/README.md) · [Rust wire specification](../../../../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md)
