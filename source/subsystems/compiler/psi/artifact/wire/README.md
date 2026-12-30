# Psi artifact wire format

[Loading and sections](loading_and_sections.omg) reads the envelope.
[Verification](verification.omg) is the entry for checking its contents.
For an inspection command, follow the [module reader](../codec/inspection/module_inspection.omg)
back to the [hosted handler](../../../../../application/commands/inspect/inspect.omg).

- [Sections](codecs/sections) groups the catalogs for calls, contracts and structure with their tests.
- [Codecs](codecs) groups the actual record operations by the kind of value being transported. Start at the [semantic prefix](codecs/values/semantic_prefix.omg) for module identity or at [machine bodies](codecs/machines/scalar_machine_body.omg) for instructions.
- [Layout](codecs/layout) describes the target. [Verification helpers](verification) check ordering, operation evidence and validity.
- [Observation profiles](observation_profile.omg) describe measured execution.

Run `WireCodecTests::run` here for the local codecs. The [cross-package validation tests](../../../../../tests/compiler/wire/build.omg) build the individual validators together.

## Scalar machine bodies

The [facade](codecs/machines/scalar_machine_body.omg) owns operation tags, public row types and the read and write entry points. Start with `read_with_records` for the order of checks.

- Follow [machine formations](codecs/machines/scalar/rows/scalar_formations.omg) into [blocks and exits](codecs/machines/scalar/rows/scalar_block_rows.omg) and [operation rows](codecs/machines/scalar/rows/scalar_operation_rows.omg). The [row writer](codecs/machines/scalar/rows/scalar_row_writer.omg) encodes blocks and operations.
- For storage operands, see [field projections](codecs/machines/scalar/storage/scalar_projections.omg), [element views](codecs/machines/scalar/storage/scalar_element_views.omg), [byte views](codecs/machines/scalar/storage/scalar_byte_views.omg) and [initializers](codecs/machines/scalar/storage/scalar_initializers.omg).
- For admission, follow [control flow](codecs/machines/scalar/admission/scalar_flow_analysis.omg), [array reads](codecs/machines/scalar/admission/scalar_array_reads.omg) and [value checks](codecs/machines/scalar/admission/scalar_value_checks.omg) into [leaf arithmetic](codecs/machines/scalar/admission/scalar_leaf_checks.omg) and [crash guards](codecs/machines/scalar/admission/scalar_crash_guards.omg).
- For calls, follow [operands](codecs/machines/scalar/calls/scalar_call_operands.omg), [signatures](codecs/machines/scalar/calls/scalar_signatures.omg) and [contracts](codecs/machines/scalar/calls/scalar_contracts.omg) into [call linking](codecs/machines/scalar/calls/scalar_call_linking.omg) and [range evidence](codecs/machines/scalar/calls/scalar_range_evidence.omg).
- [Normal returns](codecs/machines/scalar/calls/normal_returns.omg) collects facts common to every normal exit for native admission. The linker makes them available to a caller only after it checks that call. These facts use scratch space in the block table and leave the published clauses and wire encoding unchanged.
- Shared record predicates, callbacks, obligations and result choices live under [records/](codecs/machines/records).

The [wire build plan](build.omg) registers the test groups. [Machine body tests](codecs/machines/scalar/tests/scalar_machine_body_test.omg) provide shared fixtures and check scalar round trips. [Array stores](codecs/machines/scalar/tests/scalar_array_stores_test.omg) and [element views](codecs/machines/scalar/tests/scalar_element_views_test.omg) exercise storage operations through the facade.

[Psi semantics](../../semantics/README.md) · [Rust wire specification](../../../../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md)
