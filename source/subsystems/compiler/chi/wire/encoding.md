# `CHI\0` Version 1 Wire Encoding

Normative byte-level layout for the Omega Chi wire codec in
[`encoder.omg`](encoder.omg) and [`decoder.omg`](decoder.omg).

## Conventions

- All multi-byte integers are little-endian (`u16`, `u32`, `u64`, 16-byte two's-complement `i128`).
- Booleans are `u8`: `0 = false`, `1 = true` (any value `>= 2` fails closed).
- Dense handle IDs (`ChiStrId`, `ChiTypeId`, `ChiTermId`, `ChiPropId`, `ChiExprId`, `ChiStmtId`) are 1-based `u32` (`0 = none/empty`).
- Table indices (`decl_index`, `import_index`, `service_import`, `param_index`, `local_index`, `LocalMachine`, `ImportedMachine`, `NestedMachine`) are 0-based `u32`.
- `entry_machine` and `parent_machine` are 1-based `u32` (`0 = none`, `1..=machine_count`).

## Header (12 bytes)

| Offset | Type | Value |
| --- | --- | --- |
| `0..4` | `[u8; 4]` | Magic `b"CHI\0"` (`43 48 49 00`) |
| `4..8` | `u32` | Format version `1` (exact match required) |
| `8..12` | `u32` | Flags `0` (reserved; non-zero fails closed) |

## Canonical Section Order

1. `string_pool`: `count: u32`, each `byte_len: u32` + valid UTF-8 bytes.
2. `types`: `count: u32`, tagged `ChiType` (`1=Unit`, `2=Scalar`, `3=FixedArray`, `4=SharedSlice`, `5=MutableSlice`, `6=SharedRef`, `7=MutableRef`, `8=LocalNominal`, `9=ImportedNominal`, `10=PackedVector`).
3. `local_nominals`: `count: u32`, each `name: u32`, `kind: u8 (1=Record|2=Sum)`, `multiplicity: u8 (0=Copy|1=Linear)`, `origin`, members (`field_count` of `(name, field_type)` or `case_count` of `(name, payload_type)`).
4. `imported_nominals`: `count: u32`, each `package_name`, `module_path`, `declaration_name`, `type_args`, `origin`.
5. `imported_machines`: `count: u32`, each `package_name`, `module_path`, `declaration_name`, `is_requirement_slot: bool`, `params` of `(name, param_type, borrow_mode)`, `return_type`, `reaches`, `origin`.
6. `terms`: `count: u32`, strict postorder (`1 <= child < current_id`): `1=IntConst(i128)`, `2=Param(u32)`, `3=Result`, `4=SliceLength(term)`, `5=Field(term, str)`, `6=Binary(op, left, right)`, `7=Old(term)`, each followed by `origin`.
7. `props`: `count: u32`, strict postorder (`1 <= child < current_id`): `1=BoolConst(bool)`, `2=Compare(op, left_term, right_term)`, `3=And`, `4=Or`, `5=Not`, `6=Implies`, each followed by `origin`.
8. `exprs`: `count: u32`, strict postorder (`1 <= child < current_id`), tags `1..=22`, each followed by `origin`.
9. `stmts`: `count: u32`, strict postorder (`1 <= nested_stmt < current_id`), tags `1..=9`, each followed by `origin`.
10. `machines`: `count: u32`, `entry_machine: u32`, followed by `count` machines (`name`, `is_public`, `parent_machine`, `params`, `return_type`, `requires`, `ensures`, `reaches`, `crashes`, `ranking`, `body_stmts`, `origin`).
11. End-of-stream check: zero trailing bytes allowed.
