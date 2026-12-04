# Operator-introducer retirement inventory

NEW-OMS-OPERATOR-INTRODUCER-INVENTORY. Measured at `82741ec439` on Linux x86-64
(z181), with counts and paths rechecked at `3b24dc9383`. This inventory lists
every surface the "Introducer retirement" leg of **OPERATOR-MACHINE-SUPPLY**
(TASKS.md) must remove — the separate `operator` keyword — once source
migrations finish. Because the token-binding rule already covers both
introducers (`9913f44891`), only the source census, compiler surfaces,
migration routing, and removal order remain. Delete this file once the
`operator` introducer, `Item::Operator`, and `MachineSupplyMode::Boundary` are
gone.

## Source census: 129 `operator`-introduced declarations

All declarations using the `operator` introducer (`git ls-files
'*.omg'`; `public`-prefixed forms included):

| Bucket | Count | Where |
|---|---|---|
| `boundary operator` — library | 126 | `core/float_operations.omg` |
| plain `operator` — samples | 3 | `samples/cli/probes/domain_operator_roster/main.omg` 2; `samples/cli/probes/module_domain_path/units.omg` 1 |
| plain `operator` — library | 0 | none remain |

Recount after each landing.

## Introducer surfaces to retire

- **Parse.** `01_tokens-to-syntax-trees/src/declarations/operators.rs`:
  `parse_operator_definition` parses both boundary and nonboundary root
  declarations. Trait requirements already reject it (`parse_trait_definition`)
  and use `machine + name(...)`.
- **Representation.** `Item::Operator(OperatorDefinition)` in
  `representations/syntax-trees/declarations/items.rs`, plus its consumers:
  `syntax-trees/copying/items.rs`, `syntax-trees/inspection/items.rs`, and
  `lowering.rs` and `preparation_const_evaluation.rs` in
  `02_syntax-trees-to-symbol-resolved-trees/src/`.
- **Resolution.** `token_bindings` in
  `02_syntax-trees-to-symbol-resolved-trees/src/lowering_machine.rs` checks
  duplicate token/owner/shape bindings across both introducers
  (alpha-normalized by first occurrence); remove its dual-introducer branch
  with the introducer.
- **Supply mode.** `MachineSupplyMode::Boundary` — still assigned by
  `lowering_machine.rs` — appears in 8 files under `omega-rust/psi/` and can
  go once source migrations finish.

## Migration routing

- **126 tokenless library `boundary operator` rows** → `boundary
  requirement` via **TOP-LEVEL-BOUNDARY-REQUIREMENTS**.
- **3 plain `operator` rows (all in `samples/cli/probes`)** → root-scoped
  declarations move to `machine` with a fixed token; domain-member declarations
  move to the domain's requirement/member form.

## Removal order

1. Migrate sources per the routing above.
2. Delete the root parse arms in `declarations.rs`, then
   `parse_operator_definition`.
3. Delete `Item::Operator` and its consumers.
4. Collapse the dual-introducer branch of token binding.
5. Delete `MachineSupplyMode::Boundary` (8 files) once nothing assigns it.

## Standing constraints

- Keep the operation, static telescope, signature, contract, visibility, and
  selected conformance row as a canonical kind distinct from trait
  requirements; bind installed execution to the selected provider and token
  era.
