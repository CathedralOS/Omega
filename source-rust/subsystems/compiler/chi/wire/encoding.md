# Chi Wire Encoding (`CHI\0`, Version 1)

Governing specification: [wiki/spec/chi/chi.md](../../../../../wiki/spec/chi/chi.md)

This document specifies every byte of the `CHI\0` Version 1 binary format
implemented by `chi-wire` (Rust) and `{omega}/compiler/chi/wire` (Omega).
Both producers and decoders MUST agree byte-for-byte on identical ordered
inputs. Pre-release revisions evolve producers, decoders, and test vectors
together; no compatibility decoder is required.

## Primitive Conventions

- All multi-byte integers (`u16`, `u32`, `u64`, `i128`) are **little-endian**.
- Booleans occupy 1 byte: `0x00 = false`, `0x01 = true`. Any other byte MUST be
  rejected.
- Dense 1-based handles (`ChiStrId`, `ChiTypeId`, `ChiTermId`, `ChiPropId`,
  `ChiExprId`, `ChiStmtId`) encode `0` as `NONE` (or `""` for `ChiStrId`) and
  `1..=table_count` as the 1-based entry index.
- Optional 0-based machine indices (`entry_machine`, `parent_machine`) encode
  `0` as `None` and `index + 1` (`1..=machine_count`) as `Some(index)`.
- **Strictly excluded from the wire:** process pointers, live compiler handles,
  admission seals, trusted witnesses, proof evidence, and deployment grants.
- Unknown tags, non-zero reserved flags, invalid UTF-8, count overflows,
  postorder violations, out-of-bounds references, and trailing bytes MUST all
  fail closed.

## Header (12 bytes)

| Offset | Size | Field | Value |
| --- | --- | --- | --- |
| `0` | 4 | Magic | `0x43 0x48 0x49 0x00` (`"CHI\0"`) |
| `4` | 4 | Format Version (`u32` LE) | `1` (exact match required) |
| `8` | 4 | Flags (`u32` LE) | `0` (all reserved bits MUST be `0`) |

## Cold Origin Encoding (`ChiOrigin`)

| Tag (`u8`) | Variant | Payload |
| --- | --- | --- |
| `0` | `None` | (none) |
| `1` | `SourceSpan` | `file_id: u32`, `start_byte: u32`, `byte_len: u32` |
| `2` | `GeneratorLocation` | `guest_pc: u64`, `op_index: u32`, `tag: u32` (`ChiStrId`) |

## Canonical Table Order

Tables appear in fixed order `1..=10`. Every table begins with a `u32` count
checked against `ChiDecodeLimits` and remaining input bytes before allocating.

### Table 1: `string_pool`

- `count: u32` (entries assigned 1-based `ChiStrId(1..=count)`; `ChiStrId(0)`
  always denotes `""`).
- Repeated `count` times:
  - `byte_len: u32`
  - `utf8_bytes: [u8; byte_len]` (validated UTF-8).

### Table 2: `types`

- `count: u32` (entries assigned 1-based `ChiTypeId(1..=count)`).
- Repeated `count` times: `tag: u8` + payload:

| Tag (`u8`) | Variant | Payload |
| --- | --- | --- |
| `1` | `Unit` | (none) |
| `2` | `Scalar` | `scalar: u8`, `secrecy: u8`, `policy: u8` |
| `3` | `FixedArray` | `element: u32`, `length: u64` |
| `4` | `SharedSlice` | `element: u32` |
| `5` | `MutableSlice` | `element: u32` |
| `6` | `SharedRef` | `target: u32` |
| `7` | `MutableRef` | `target: u32` |
| `8` | `LocalNominal` | `decl_index: u32` |
| `9` | `ImportedNominal` | `import_index: u32` |
| `10` | `PackedVector` | `element: u8`, `lanes: u16`, `secrecy: u8` |

Scalar tags (`ChiScalarType`): `1=Bool8`, `2=U8`, `3=U16`, `4=U32`, `5=U64`,
`6=U128`, `7=I8`, `8=I16`, `9=I32`, `10=I64`, `11=I128`, `12=F32`, `13=F64`,
`14=Usize`, `15=Isize`, `16=F16`.

Secrecy tags (`ChiSecrecy`): `0=Public`, `1=Secret`.

Overflow policy tags (`ChiOverflowPolicy`): `0=Exact`, `1=Wrapping`,
`2=Saturating`.

### Table 3: `local_nominals`

- `count: u32`
- Repeated `count` times:
  - `name: u32` (`ChiStrId`)
  - `kind: u8` (`1=Record`, `2=Sum`)
  - `multiplicity: u8` (`0=Copy`, `1=Linear`)
  - `origin: ChiOrigin`
  - If `kind == 1` (`Record`):
    - `field_count: u32`
    - Repeated `field_count` times: `field_name: u32`, `field_type: u32`
  - If `kind == 2` (`Sum`):
    - `case_count: u32`
    - Repeated `case_count` times: `case_name: u32`, `payload_type: u32` (`0 = None`)

### Table 4: `imported_nominals`

- `count: u32`
- Repeated `count` times:
  - `package_name: u32`, `module_path: u32`, `declaration_name: u32`
  - `type_arg_count: u32`, repeated `arg_type: u32`
  - `origin: ChiOrigin`

### Table 5: `imported_machines`

- `count: u32`
- Repeated `count` times:
  - `package_name: u32`, `module_path: u32`, `declaration_name: u32`
  - `is_requirement_slot: u8` (`0 | 1`)
  - `param_count: u32`, repeated `(param_name: u32, param_type: u32, borrow_mode: u8)`
    where `borrow_mode` is `0=Owned`, `1=SharedBorrow`, `2=MutableBorrow`
  - `return_type: u32`
  - `reach_count: u32`, repeated `reach_name: u32`
  - `origin: ChiOrigin`

### Table 6: `terms` (strictly postorder)

- `count: u32` (assigned `current_id = 1..=count`; every child `ChiTermId`
  MUST satisfy `1 <= child < current_id`).
- Repeated `count` times: `tag: u8`, payload, `origin: ChiOrigin`:

| Tag (`u8`) | Variant | Payload |
| --- | --- | --- |
| `1` | `IntConst` | `value: i128` |
| `2` | `Param` | `param_index: u32` |
| `3` | `Result` | (none) |
| `4` | `SliceLength` | `inner: u32` |
| `5` | `Field` | `base: u32`, `field_name: u32` |
| `6` | `Binary` | `op: u8`, `left: u32`, `right: u32` |
| `7` | `Old` | `inner: u32` |

`ChiTermBinaryOp`: `1=Add`, `2=Sub`, `3=Mul`, `4=BitAnd`, `5=BitOr`,
`6=BitXor`, `7=Shl`, `8=Shr`.

### Table 7: `props` (strictly postorder)

- `count: u32` (assigned `current_id = 1..=count`; every child `ChiPropId`
  MUST satisfy `1 <= child < current_id`).
- Repeated `count` times: `tag: u8`, payload, `origin: ChiOrigin`:

| Tag (`u8`) | Variant | Payload |
| --- | --- | --- |
| `1` | `BoolConst` | `value: u8` (`0 | 1`) |
| `2` | `Compare` | `op: u8`, `left: u32`, `right: u32` |
| `3` | `And` | `left: u32`, `right: u32` |
| `4` | `Or` | `left: u32`, `right: u32` |
| `5` | `Not` | `inner: u32` |
| `6` | `Implies` | `premise: u32`, `conclusion: u32` |

`ChiCompareOp`: `1=Eq`, `2=Ne`, `3=Lt`, `4=Le`, `5=Gt`, `6=Ge`.

### Table 8: `exprs` (strictly postorder)

- `count: u32` (assigned `current_id = 1..=count`; every child `ChiExprId`
  MUST satisfy `1 <= child < current_id`).
- Repeated `count` times: `tag: u8`, payload, `origin: ChiOrigin`:

| Tag (`u8`) | Variant | Payload |
| --- | --- | --- |
| `1` | `ConstBool` | `value: u8` |
| `2` | `ConstInt` | `value: i128`, `scalar: u8`, `secrecy: u8`, `policy: u8` |
| `3` | `ConstFloat` | `bits: u64`, `scalar: u8` |
| `4` | `Param` | `param_index: u32` |
| `5` | `Local` | `local_index: u32` |
| `6` | `Binary` | `op: u8`, `left: u32`, `right: u32` |
| `7` | `Unary` | `op: u8`, `operand: u32` |
| `8` | `Cast` | `operand: u32`, `target: u32` |
| `9` | `Classify` | `operand: u32` |
| `10` | `Declassify` | `operand: u32`, `service_import: u32` |
| `11` | `Select` | `condition: u32`, `when_true: u32`, `when_false: u32` |
| `12` | `SliceLength` | `slice: u32` |
| `13` | `IndexLoad` | `base: u32`, `index: u32` |
| `14` | `Subslice` | `base: u32`, `start: u32`, `end: u32`, `mutable: u8` |
| `15` | `FieldRead` | `base: u32`, `field_name: u32` |
| `16` | `BorrowPlace` | `base: u32`, `mutable: u8` |
| `17` | `RecordLiteral` | `nominal_type: u32`, `field_count: u32`, repeated `(field_name: u32, value: u32)` |
| `18` | `SumLiteral` | `nominal_type: u32`, `case_name: u32`, `payload: u32` (`0 = None`) |
| `19` | `ArrayLiteral` | `element_type: u32`, `elem_count: u32`, repeated `elem: u32` |
| `20` | `Call` | `target_tag: u8`, `target_index: u32`, `arg_count: u32`, repeated `arg: u32` |
| `21` | `SimdOp` | `op: u8`, `lane_mask: u32`, `arg_count: u32`, repeated `arg: u32` |
| `22` | `Move` | `operand: u32` |

`ChiBinaryOp`: `1=Add`, `2=Sub`, `3=Mul`, `4=Div`, `5=Rem`, `6=BitAnd`,
`7=BitOr`, `8=BitXor`, `9=Shl`, `10=Shr`, `11=Eq`, `12=Ne`, `13=Lt`, `14=Le`,
`15=Gt`, `16=Ge`, `17=LogAnd`, `18=LogOr`.

`ChiUnaryOp`: `1=Neg`, `2=Not`, `3=BitNot`.

`ChiCallTarget` tags: `1=LocalMachine`, `2=ImportedMachine`, `3=NestedMachine`.

`ChiSimdOp`: `1=Add`, `2=Sub`, `3=Mul`, `4=Fma`, `5=BitAnd`, `6=BitOr`,
`7=BitXor`, `8=Min`, `9=Max`, `10=Splat`, `11=ExtractLane`, `12=InsertLane`,
`13=Shuffle`, `14=PairedSingleMulAdd`.

### Table 9: `stmts` (strictly postorder)

- `count: u32` (assigned `current_id = 1..=count`; every nested `ChiStmtId`
  MUST satisfy `1 <= child < current_id`).
- Repeated `count` times: `tag: u8`, payload, `origin: ChiOrigin`:

| Tag (`u8`) | Variant | Payload |
| --- | --- | --- |
| `1` | `Let` | `local_index: u32`, `name: u32`, `value_type: u32`, `mutable: u8`, `init: u32` |
| `2` | `AssignLocal` | `local_index: u32`, `value: u32` |
| `3` | `AssignField` | `base: u32`, `field_name: u32`, `value: u32` |
| `4` | `IndexStore` | `base: u32`, `index: u32`, `value: u32` |
| `5` | `ExprStmt` | `expr: u32` |
| `6` | `LocalMatch` | `scrutinee: u32`, `arm_count: u32`, repeated `ChiMatchArm` |
| `7` | `Return` | `value: u32` (`0 = None`) |
| `8` | `Transition` | `target_tag: u8`, `target_index: u32`, `arg_count: u32`, repeated `arg: u32` |
| `9` | `Crash` | `cause: u8` (`1=Trap`, `2=Abort`) |

`ChiMatchArm`:
- `pattern_tag: u8`:
  - `1` (`Wildcard`): (no payload)
  - `2` (`BoolLiteral`): `value: u8`
  - `3` (`IntLiteral`): `value: i128`
  - `4` (`SumCase`): `case_name: u32`, `has_binding: u8` (`0 | 1`), if `1`: `binding_local: u32`
- `body_stmt_count: u32`, repeated `stmt_id: u32` (`1 <= stmt_id < current_id`)
- `result_expr: u32` (`0 = None`, else valid `ChiExprId`)
- `arm_origin: ChiOrigin`

### Table 10: `machines` and `entry_machine`

- `count: u32`
- `entry_machine: u32` (`0 = None`, `1..=count = Some(entry - 1)`)
- Repeated `count` times:
  - `name: u32`
  - `is_public: u8`
  - `parent_machine: u32` (`0 = None`, `1..=count = Some(parent - 1)`)
  - `param_count: u32`, repeated `(param_name: u32, param_type: u32, borrow_mode: u8)`
  - `return_type: u32`
  - `requires_count: u32`, repeated `prop_id: u32`
  - `ensures_count: u32`, repeated `prop_id: u32`
  - `reaches_count: u32`, repeated `reach_name: u32`
  - `crashes_count: u32`, repeated `cause: u8`
  - `ranking_tag: u8`:
    - `0` (`None`): (no payload)
    - `1` (`Term`): `term_id: u32`
    - `2` (`Lexicographic`): `term_count: u32`, repeated `term_id: u32`
  - `body_stmt_count: u32`, repeated `stmt_id: u32`
  - `origin: ChiOrigin`

### End of Stream

No trailing bytes are permitted after the last machine entry.

## Golden Test Vector (`read_byte`, 373 bytes)

Canonical `read_byte(bytes: &[u8], index: usize) -> u8` with
`requires index < bytes.length` and `GeneratorLocation { guest_pc: 0x8000_1000,
op_index: 3, tag: "lbz" }`:

```hex
434849000100000000000000
04000000030000006c627a05000000627974657305000000696e64657809000000726561645f62797465
0300000002020000020e00000401000000
000000000000000000000000
0300000002000000000200100080000000000300000001000000
04010000000200100080000000000300000001000000
02010000000200100080000000000300000001000000
01000000020303000000020000000200100080000000000300000001000000
0300000004000000000200100080000000000300000001000000
04010000000200100080000000000300000001000000
0d01000000020000000200100080000000000300000001000000
0100000007030000000200100080000000000300000001000000
010000000100000004000000010000000002000000020000000300000001030000000200000000
010000000100000001000000000000000000000000000000000100000001000000
0200100080000000000300000001000000
```

