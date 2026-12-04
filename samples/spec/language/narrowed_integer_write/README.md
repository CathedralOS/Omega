# Narrowed integer writes

Each program passes an `i64` value to `store`, which converts it to `i8`
before writing through a mutable reference. `PortableByte.value` is declared
as `i8`, and the [fixed layout](../../../../../wiki/spec/layouts/plans.md#placement-vocabulary)
places that field at offset zero. The local pair views the entire two-byte array
as a record. The other programs view its first byte as `LayoutStorage`.
A successful run observes 70 in the original byte and 85 in the adjacent byte.

Each rejection twin supplies 200 in place of 70. In the generic helper and
target-selected interface, callers must prove the `i8` range required by
the signature. In the other programs, the exact cast in `store` checks the
range. The target-body pair binds the same interface to separate x86 and Arm
implementations.

| Value reaches the store through | Positive | Rejection twin |
| --- | --- | --- |
| A local | [local](local/main.omg) | [invalid_local](invalid_local/main.omg) |
| A record field | [field](field/main.omg) | [invalid_field](invalid_field/main.omg) |
| A forwarded parameter | [parameter](parameter/main.omg) | [invalid_parameter](invalid_parameter/main.omg) |
| A completed call | [call_result](call_result/main.omg) | [invalid_call_result](invalid_call_result/main.omg) |
| A selected match arm | [match_join](match_join/main.omg) | [invalid_match_join](invalid_match_join/main.omg) |
| A transition argument | [other_state](other_state/main.omg) | [invalid_other_state](invalid_other_state/main.omg) |
| A generic helper | [other_machine](other_machine/main.omg) | [invalid_other_machine](invalid_other_machine/main.omg) |
| A named constant | [const_name](const_name/main.omg) | [invalid_const_name](invalid_const_name/main.omg) |
| A target-selected implementation | [target_body](target_body/main.omg) | [invalid_target_body](invalid_target_body/main.omg) |
