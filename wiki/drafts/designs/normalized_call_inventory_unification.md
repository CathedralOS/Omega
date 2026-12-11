# Normalized call-inventory unification design

The measurements below predate the 2026-11-06 retirement of source `dyn`. The
call-shape and result-handling design stays useful, but selector-table types
are legacy vocabulary. [Machine values and some packages](machine_values_some.md)
govern the replacement; this note does not reauthorize whole-trait runtime
tables or global witness rosters.

NEW-NAL-CALL-INVENTORY-UNIFICATION-DESIGN. Measured at `d7d4a88331b` on
linux x86-64 (z157). This draft designs the call unification flagged under
normalized ABI lowering (completed) (TASKS.md ~:3126): "dynamic
arguments/dispatch still split the target call inventory by signature
shape. Extend the ordinary `Call` and its explicit result custody with
argument classes and callee sources realized by the target's calling
policy as native descriptor support lands. Preserve the foreign
formal-order mapping and independent checks; do not introduce another
call family for each newly supported signature combination." Delete this note
once the unified `Call` lands and the eight old variants leave
`TargetUnitOperation`.

## Problem

`target_operations/operations/unit.rs::TargetUnitOperation` holds eight call
variants that differ only in signature shape, not semantics:

| Variant | Callee source | Argument classes | Result custody |
|---|---|---|---|
| `Call` | direct `MachineId` + `NativeCallOrigin` | `TargetUnitScalarCallArgument` prefix + `Vec<TargetStructuralArgument>` | `TargetCallResult` (Unit/Scalar/Structural + reference results) |
| `StructuralScalarCallWithDynamicArguments` | direct `MachineId` | structural + `TargetDynamicDescriptorArgument` (each expands to `{data, table}` pair) | `AbstractResult` + `TargetUnitScalarHomeRequirement` |
| `StructuralUnitCallWithDynamicArguments` | direct `MachineId` | structural + dynamic descriptor | none |
| `StoredDynamicScalarCall` | `AbstractStoredDynamicDispatch` (stored descriptor reload) | one `TargetStructuralArgument` (the descriptor projection) | `AbstractResult` + scalar home |
| `DynamicScalarCall` | `AbstractReboundDynamicDispatch` | `initial_argument` + `rebound_argument` structural pair | `AbstractResult` + scalar home |
| `DynamicUnitCall` | `AbstractReboundDynamicDispatch` | same pair | none |
| `DynamicParameterScalarCall` | `AbstractParameterDynamicDispatch` + `parameter_abi` + `requirement` + `table_slot_byte_offset` + `dispatch_call_plan` | none beyond the descriptor parameter | `AbstractResult` + scalar home |
| `DynamicParameterUnitCall` | same | same | none |

Status: the seven descriptor rows merged into one `CallDynamic` op, which was
then deleted along with the data-attached dynamic route; named-implementation
selectors will add their own dynamic callee variant. What remains is joining
`Call` and `NormalizedForeignCall`; the dynamic rows below document the retired
design only.

Two separate leaves sit beside them: `NormalizedForeignCall` (evaluated import
leaf: `boundary` + `provider_execution` + `binding`, foreign scalar/structural
arguments, `Option<TargetUnitScalarHomeRequirement>`) and `BoundarySettlement`
(boundary leaf with scalar/structural/byte-sequence arguments and completion
evidence).

This split causes three problems:

- **Every signature shape adds a new variant.** `*ScalarCall*` vs `*UnitCall`
  duplicates exist only because result placement lives in the variant name
  instead of the `TargetCallResult` enum `Call` already uses.
- **Lowering loses argument interleave.** `NormalizedForeignCall` accepts
  structural arguments only when the scalar lane is empty because "a mixed
  signature cannot rejoin its exact plan positions without a wider coordinate."
  Every `*WithDynamicArguments` variant has the same bug: splitting into scalar
  prefix, structural tail, and dynamic tail erases interleaved parameter order.
- **Every consumer splits N ways.** Legalization
  (`t2s/legalization/scalar_graph_input/target/unit.rs` and `indirect_calls.rs`)
  handles `Call`, `NormalizedForeignCall`, and the parameter-descriptor pair,
  leaving `StoreDynamicDescriptor`, rebound/stored calls, and both
  `*WithDynamicArguments` variants dead downstream until mirrored.

## Producers and consumers (census)

- **Producers:** `a2t/lowering/unit/{dynamic,parameter_dynamic}.rs`,
  `lowering/unit/structural_scalar/dynamic_arguments.rs`, and
  `lowering/control_flow/operations.rs` (`Call`). Upstream,
  `terminal-psi-to-abstract-operations` routes classification in
  `lowering/machine/operation/routing.rs`.
- **Validation:** `a2t/validation/structural_call_arguments.rs` and
  `structural_argument_sources.rs` check each family's arguments against the
  declaration and calling policy.
- **Consumers:** `t2s/legalization/scalar_graph_input/target/unit.rs` (plus
  `indirect_calls.rs`) handles `Call`, `NormalizedForeignCall` (structural args
  via borrowed single-pointer mirror), and `DynamicParameter{Scalar,Unit}Call`;
  stored/rebound calls and `*WithDynamicArguments` stop there. Selection
  (`selection/scalar_call_abi/*`), emitters, ISA `selected_form_encoding` rows,
  `machine_effects` call models, and `image-emission`
  (`normalized_foreign_calls`, `dynamic_conformance_codec`,
  `function_fragments`) each re-implement native calling transport per family.
- **Sibling tasks** (kept separate): missing dynamic legalization belongs to
  **RESTORE-DYNAMIC-DESCRIPTOR-AND-TABLE-CUSTODY**; callback transport to
  **CALLBACK-PRIVATE-MATERIALIZATION**; NF structural mirrors sit under
  normalized ABI lowering (completed).

## Design

Replace all eight variants with one `Call` carrying three orthogonal fields:

```rust
Call {
    // who is being invoked and how the target address is obtained
    callee: TargetCallCallee,
    // the complete ABI plan for the signature (unchanged carrier)
    call_plan: CallPlan,
    // argument stream in authored formal order (new; see below)
    arguments: Vec<TargetCallArgument>,
    // explicit result custody (unchanged: Unit | Scalar | Structural)
    result: TargetCallResult,
    // shared edges (unchanged)
    claim_transfers: Vec<ClaimTransfer>,
    requirement_obligations: Vec<ObligationId>,
    crash_continuations: Vec<CrashRouteBucket>,
    psi_operation: OperationId,
}

enum TargetCallCallee {
    /// Direct call on a declared machine; NativeCallOrigin distinguishes
    /// authored vs installed-provider completion evidence.
    Direct { origin: NativeCallOrigin, callee: MachineId },
    /// Indirect through a descriptor materialized by StoreDynamicDescriptor.
    StoredDescriptor { dynamic_dispatch: AbstractStoredDynamicDispatch },
    /// Rebound dispatch: initial + rebound argument pair retained.
    Rebound { dynamic_dispatch: AbstractReboundDynamicDispatch },
    /// Indirect through a slot of this function's borrowed descriptor
    /// parameter: requirement row + erased adapter plan + table offset.
    ParameterRequirement {
        dynamic_dispatch: AbstractParameterDynamicDispatch,
        parameter_abi: TargetDynamicDescriptorParameterAbi,
        requirement: TerminalDynamicRequirement,
        dispatch_call_plan: CallPlan,
        table_slot_byte_offset: u32,
    },
    /// Evaluated import leaf: provider execution + normalized binding.
    Foreign {
        boundary: BoundaryMachineId,
        provider_execution: ProviderExecutionBinding,
        binding: NormalizedForeignCallBinding,
    },
}

enum TargetCallArgument {
    Scalar(TargetUnitScalarCallArgument),
    Structural(TargetStructuralArgument),
    /// One authored existential descriptor formal — expands to the
    /// `{data, table}` ABI pair, so one entry carries two placements.
    DynamicDescriptor(TargetDynamicDescriptorArgument),
    /// Normalized-foreign rows keep their evaluated-plan argument types.
    ForeignScalar(NormalizedForeignScalarArgument),
    ForeignStructural(NormalizedForeignStructuralArgument),
}
```

A single `Vec<TargetCallArgument>` in written parameter order supplies the
"wider coordinate" `NormalizedForeignCall` needed: scalar and structural lanes
can interleave freely, and foreign parameter order is preserved directly rather
than guessed later.

`result: TargetCallResult` already covers Unit, Scalar(home), and
Structural(result, callee_result, result_home, reference_results). Every
`result: AbstractResult` + `result_home` pair collapses into `Scalar(home)`
(pointing to the result via `defining_operation`/`source_value`), and `Unit`
absorbs both `*UnitCall` variants.

`StoreDynamicDescriptor`, `PortWrite`, `BoundarySettlement`, `Continue`, and
`Return` stay separate: `StoreDynamicDescriptor` is a store, not a call, and
boundary leaves hold settlement evidence outside the call model.

## Invariants

1. **Parameter order is explicit data.** `arguments[argument_index]` records the written
   parameter index (scalar args already carry `parameter_index`). Validation
   reconstructs the plan and result placement from the same inputs as today.
2. **No variant per signature.** Any mix of scalar, structural, and descriptor
   arguments uses `Call`; new argument *classes* extend the argument enum,
   never `TargetUnitOperation`.
3. **Descriptor metadata stays verbatim.** `StoredDescriptor`, `Rebound`, and
   `ParameterRequirement` carry their dispatch, ABI, and table-offset rows
   untouched rather than recomputing them.
4. **Foreign calls keep evaluated evidence.** `Foreign` preserves `boundary`,
   `provider_execution`, and `binding`; lowering never re-parses locator or
   calling-plan strings.
5. **One result enum.** `Scalar(home)`, `Unit`, and `Structural` eliminate
   scalar/unit variant pairs, keeping `result_home: Option<...>` inside the
   same shape.

## Migration order

1. **Add `TargetCallCallee`, `TargetCallArgument`, and unified `Call` behind
   conversion constructors.** Mechanically route all eight variants through
   `Call` accessors; only `target-operations` changes here.
2. **Switch producers.** Update `a2t/lowering/unit/*` and
   `lowering/control_flow/operations.rs` to construct unified `Call` directly,
   keeping argument admission rules unchanged.
3. **Unify validation.** Give `structural_call_arguments.rs` and
   `structural_argument_sources.rs` one entry point per callee kind, sharing
   argument iteration across replays.
4. **Switch legalization and selection to `Call`.** NF structural mirrors and
   RESTORE-DYNAMIC-DESCRIPTOR-AND-TABLE-CUSTODY then target one op instead of N
   variants, avoiding one new legalization mirror per family.
5. **Delete the eight old variants** from `TargetUnitOperation` once unused.
   Backend selected-form and image-emission encodings keep their per-transport
   rows (those are encodings, not call families).

Step 1 lands cleanly on its own behind accessors; steps 4–5 coordinate with the
sibling tasks without blocking them.

## Non-goals

- No semantic changes: admission, custody, plan reconstruction, and rejections
  stay identical at every stage.
- No new argument classes; foreign scalar and structural rows keep their
  evaluated types instead of merging into domestic ones.
- `StoreDynamicDescriptor`, `BoundarySettlement`, `PortWrite`, and non-call
  terminators are out of scope.
- Callback transport (CALLBACK-PRIVATE-MATERIALIZATION) and dynamic
  legalization (RESTORE-DYNAMIC-DESCRIPTOR-AND-TABLE-CUSTODY) stay in their own
  tasks; this work just removes the need for future per-signature variants.
