# Exact optimization rules

Run `./target/release/xtask check-boundary` to compare this table with the Rust selection
vocabulary and the Omega catalog. Qualification saves the same comparison in
`optimization-inventory.json`. It checks selection metadata only. It gives no
credit for execution, semantic preservation, or optimality.
The [optimization contract](../../../../../wiki/spec/build/optimizations.md#release-rollback-and-promotion)
defines selection and promotion. Rules marked `Default` are enabled by default
in `BuildPlan.optimizations` (owner ruling, 2026-12-18); rules marked
`Experimental` remain opt-in. An empty selection (via
`Optimizations::disable_all` or `--disable-optimization`) runs no optional
optimization passes (including graph extraction, loop fusion,
auto-vectorization, PGO block layout, and post-allocation peepholes). See the
[native search inventory](../../psi-to-code/optimization_inventory.md).
There is no debug/release bundle and no `O0`, `O1`, `O2`, or `O3` alias.

## Exact rule inventory

<!-- exact-rule-inventory:start -->
| Exact rule | Phase | Applicability | Status | Rollback | Owner review |
| --- | --- | --- | --- | --- | --- |
| `ControlFlowCleanup` | Psi | Target-independent | Default | `--disable-optimization ControlFlowCleanup` | Required |
| `SparseConditionalConstantPropagation` | Psi | Target-independent | Default | `--disable-optimization SparseConditionalConstantPropagation` | Required |
| `CopyPropagation` | Psi | Target-independent | Default | `--disable-optimization CopyPropagation` | Required |
| `GlobalValueNumbering` | Psi | Target-independent | Default | `--disable-optimization GlobalValueNumbering` | Required |
| `DeadPureScalarElimination` | Psi | Target-independent | Default | `--disable-optimization DeadPureScalarElimination` | Required |
| `ProofCheckElision` | Psi | Target-independent | Default | `--disable-optimization ProofCheckElision` | Required |
| `SelectedIncomingU12ExactAddImmediate` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingU12ExactAddImmediate` | Required |
| `X86RelaxConditionalBranchesToRel8` | FunctionRelativeLayout | x86-64 | Experimental | `--disable-optimization X86RelaxConditionalBranchesToRel8` | Required |
| `SelectedIncomingU12ExactSubtractImmediate` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingU12ExactSubtractImmediate` | Required |
| `SharedEntryFixedViewCopyAfterCompareBeforeBranch` | AllocationRecovery | Target-independent | Experimental | `--disable-optimization SharedEntryFixedViewCopyAfterCompareBeforeBranch` | Required |
| `ActiveResidentImmediateU64MultiUseRematerialization` | AllocationRecovery | Target-independent | Experimental | `--disable-optimization ActiveResidentImmediateU64MultiUseRematerialization` | Required |
| `X86SelectXorZeroI64Materialization` | PostAllocationMachine | x86-64 | Experimental | `--disable-optimization X86SelectXorZeroI64Materialization` | Required |
| `SelectedIncomingU12CompareImmediate` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingU12CompareImmediate` | Required |
| `SelectedIncomingLiteralExtensionElimination` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingLiteralExtensionElimination` | Required |
| `SelectedIncomingU12Load8IndexedOffset` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingU12Load8IndexedOffset` | Required |
| `SelectedIncomingLiteralCopyMaterialization` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingLiteralCopyMaterialization` | Required |
| `SelectedIncomingU12ByteViewAddressOffset` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingU12ByteViewAddressOffset` | Required |
| `SelectedIncomingExactDivideIdentityCopy` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingExactDivideIdentityCopy` | Required |
| `SelectedIncomingWrappingRemainderOneZeroMaterialization` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingWrappingRemainderOneZeroMaterialization` | Required |
| `SelectedIncomingBitwiseAndZeroMaterialization` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingBitwiseAndZeroMaterialization` | Required |
| `SelectedIncomingBitwiseXorZeroIdentityCopy` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingBitwiseXorZeroIdentityCopy` | Required |
| `SelectedIncomingWrappingAddZeroIdentityCopy` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingWrappingAddZeroIdentityCopy` | Required |
| `SelectedIncomingBitwiseAndOnesIdentityCopy` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingBitwiseAndOnesIdentityCopy` | Required |
| `SelectedIncomingWrappingRemainderZeroDividendZeroMaterialization` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingWrappingRemainderZeroDividendZeroMaterialization` | Required |
| `SelectedIncomingExactDivideZeroDividendZeroMaterialization` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingExactDivideZeroDividendZeroMaterialization` | Required |
| `SelectedIncomingSaturatingAddZeroIdentityCopy` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingSaturatingAddZeroIdentityCopy` | Required |
| `SelectedIncomingSaturatingSubtractZeroIdentityCopy` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingSaturatingSubtractZeroIdentityCopy` | Required |
| `SelectedIncomingSaturatingDivideOneIdentityCopy` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingSaturatingDivideOneIdentityCopy` | Required |
| `SelectedIncomingSaturatingDivideZeroDividendZeroMaterialization` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingSaturatingDivideZeroDividendZeroMaterialization` | Required |
| `SelectedIncomingSaturatingSubtractZeroMinuendZeroMaterialization` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingSaturatingSubtractZeroMinuendZeroMaterialization` | Required |
| `SelectedIncomingSaturatingAddUpperBoundMaterialization` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingSaturatingAddUpperBoundMaterialization` | Required |
| `SelectedIncomingWrappingRemainderMinusOneZeroMaterialization` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingWrappingRemainderMinusOneZeroMaterialization` | Required |
| `SelectedIncomingSaturatingSubtractUpperBoundSubtrahendZeroMaterialization` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedIncomingSaturatingSubtractUpperBoundSubtrahendZeroMaterialization` | Required |
| `StateSpecialization` | Psi | Target-independent | Default | `--disable-optimization StateSpecialization` | Required |
| `RepresentationSpecialization` | Psi | Target-independent | Default | `--disable-optimization RepresentationSpecialization` | Required |
| `SelectedSameBlockCopyI64Removal` | PreAllocation | Target-independent | Experimental | `--disable-optimization SelectedSameBlockCopyI64Removal` | Required |
| `SelectedRedundantExtensionRemoval` | PreAllocation | Target-independent | Experimental | `--disable-optimization SelectedRedundantExtensionRemoval` | Required |
| `SelectedAddressOffsetFold` | PreAllocation | Target-independent | Experimental | `--disable-optimization SelectedAddressOffsetFold` | Required |
| `SelectedConstantBooleanFold` | PreAllocation | Target-independent | Experimental | `--disable-optimization SelectedConstantBooleanFold` | Required |
| `SelectedConstantBranchFold` | PreAllocation | Target-independent | Experimental | `--disable-optimization SelectedConstantBranchFold` | Required |
| `SelectedDeadCompareRemoval` | PreAllocation | Target-independent | Experimental | `--disable-optimization SelectedDeadCompareRemoval` | Required |
| `SelectedRedundantCompareRemoval` | PreAllocation | Target-independent | Experimental | `--disable-optimization SelectedRedundantCompareRemoval` | Required |
| `SelectedEquivalentCompareRemoval` | PreAllocation | Target-independent | Experimental | `--disable-optimization SelectedEquivalentCompareRemoval` | Required |
| `LoopInvariantScalarMotion` | Psi | Target-independent | Default | `--disable-optimization LoopInvariantScalarMotion` | Required |
| `SelectedCopiedCallOperandFold` | PreAllocation | Target-independent | Experimental | `--disable-optimization SelectedCopiedCallOperandFold` | Required |
| `SelectedStoredLoadForwarding` | PreAllocation | Target-independent | Experimental | `--disable-optimization SelectedStoredLoadForwarding` | Required |
| `UnsignedPowerOfTwoRemainderMask` | TargetOperations | Target-independent | Default | `--disable-optimization UnsignedPowerOfTwoRemainderMask` | Required |
| `X86ScaledIndexedLoad` | TargetOperations | x86-64 | Experimental | `--disable-optimization X86ScaledIndexedLoad` | Required |
| `SelectedAcyclicCallInlining` | SelectedLowering | Target-independent | Default | `--disable-optimization SelectedAcyclicCallInlining` | Required |
| `SelectedPackedVectorPromotion` | SelectedLowering | Target-independent | Default | `--disable-optimization SelectedPackedVectorPromotion` | Required |
| `X86ThreadDirectBranches` | FunctionRelativeLayout | x86-64 | Experimental | `--disable-optimization X86ThreadDirectBranches` | Required |
| `X86ElideFallthroughJumps` | FunctionRelativeLayout | x86-64 | Experimental | `--disable-optimization X86ElideFallthroughJumps` | Required |
| `SelectedReductionReassociation` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedReductionReassociation` | Required |
| `SelectedPressureAwareScheduling` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedPressureAwareScheduling` | Required |
| `AdvancedSpillRecovery` | AllocationRecovery | Target-independent | Experimental | `--disable-optimization AdvancedSpillRecovery` | Required |
| `RematerializationAlternatives` | AllocationRecovery | Target-independent | Experimental | `--disable-optimization RematerializationAlternatives` | Required |
| `SimultaneousObstructionCoverage` | AllocationRecovery | Target-independent | Experimental | `--disable-optimization SimultaneousObstructionCoverage` | Required |
| `SelectedBoundedExactExtraction` | SelectedLowering | x86-64 and AArch64 | Default | `--disable-optimization SelectedBoundedExactExtraction` | Required |
| `SelectedPlacementRevisiting` | SelectedLowering | x86-64 and AArch64 | Default | `--disable-optimization SelectedPlacementRevisiting` | Required |
| `SelectedExtendedSearchBudget` | SelectedLowering | x86-64 and AArch64 | Experimental | `--disable-optimization SelectedExtendedSearchBudget` | Required |
| `SelectedRegionLookback` | SelectedLowering | x86-64 and AArch64 | Experimental | `--disable-optimization SelectedRegionLookback` | Required |
| `LoopFusion` | TargetOperations | Target-independent | Default | `--disable-optimization LoopFusion` | Required |
| `AutoVectorize` | TargetOperations | Target-independent | Default | `--disable-optimization AutoVectorize` | Required |
| `PgoBlockLayout` | FunctionRelativeLayout | Target-independent | Default | `--disable-optimization PgoBlockLayout` | Required |
| `PostAllocPeephole` | FunctionRelativeLayout | Target-independent | Default | `--disable-optimization PostAllocPeephole` | Required |
| `SelectedScalarCleanup` | SelectedLowering | Target-independent | Default | `--disable-optimization SelectedScalarCleanup` | Required |
| `LoopLengthHoisting` | TargetOperations | Target-independent | Default | `--disable-optimization LoopLengthHoisting` | Required |
| `InvariantBlockParameterElimination` | TargetOperations | Target-independent | Default | `--disable-optimization InvariantBlockParameterElimination` | Required |
| `TargetTailCallOptimization` | TargetOperations | Target-independent | Default | `--disable-optimization TargetTailCallOptimization` | Required |
| `TargetInstructionFusion` | TargetOperations | Target-independent | Default | `--disable-optimization TargetInstructionFusion` | Required |
| `TargetScalarCleanup` | TargetOperations | Target-independent | Default | `--disable-optimization TargetScalarCleanup` | Required |
| `WasmPostLoweringOptimizations` | TargetOperations | Target-independent | Default | `--disable-optimization WasmPostLoweringOptimizations` | Required |
| `InterproceduralRegisterAllocation` | AllocationRecovery | Target-independent | Experimental | `--disable-optimization InterproceduralRegisterAllocation` | Required |
| `ColdCallLiveRangeSplitting` | AllocationRecovery | Target-independent | Default | `--disable-optimization ColdCallLiveRangeSplitting` | Required |
| `PostColoringCoalescing` | AllocationRecovery | Target-independent | Default | `--disable-optimization PostColoringCoalescing` | Required |
| `TailCallTrampolineBypass` | FunctionRelativeLayout | Target-independent | Default | `--disable-optimization TailCallTrampolineBypass` | Required |
| `SelectedLoopOptimization` | SelectedLowering | Target-independent | Experimental | `--disable-optimization SelectedLoopOptimization` | Required |
<!-- exact-rule-inventory:end -->

Rows follow numeric tag order. Every entry in the selection vocabulary has an
active executor (the eight historical `No executor` post-allocation names have
been retired).

## Supported composition policy

- The Rust compiler supports all nine Psi rules and runs selected rules before sealing Psi, in
  source stage 06 (`publication/optimization.rs`). `StateSpecialization` can
  settle a comparison when every incoming edge supplies a literal within a
  range that fixes its result. `RepresentationSpecialization` uses fixed-width
  computational integer ranges, including through total widening. Both keep
  the original scalar identities and leave uncertain comparisons in place.
  The native compiler runs no Psi rule.
- `AdvancedSpillRecovery`, `RematerializationAlternatives` and
  `SimultaneousObstructionCoverage` can run together. The fixed-view and
  active-resident recovery procedures each require exclusive selection.
- The x86-64 layout phase threads direct branches before choosing short conditional
  branch encodings, then elides jumps to the following instruction. Each rule is
  selected independently.
- Selected lowering runs the supported literal and structural rewrites.
  Each selection still has to pass the owning stage's composition, target
  and legality checks. Post-allocation implements the x86-64 XOR zero form.
- Selecting a Psi rule does not switch to a different native realization route.

An unsupported combination of rules, or a rule for the wrong target, fails
before physical optimization; a selected rule is never silently dropped.

A catalog entry means the name can be selected or the rule works in isolation,
not that it works across its whole phase or every program shape. Every row
stays experimental, and native realization refuses when the selected
representation, target or combination is unsupported.

## Release rollback procedure

Follow the [exact-rule rollback procedure](../../../../../wiki/spec/build/optimizations.md#release-rollback-and-promotion). It leaves the
`build.omg` selection unchanged, passes one native-build argument per affected
row (repeat it for each), saves the printed requested/applied/effective
receipt, and says how to verify and restore.

## Promotion rule

Changing a row from `Experimental` to `Recommended` or `Default` needs the
owner's decision and the evidence the public promotion contract asks for.
Completed records go in [exact-rule promotion records](README.md#exact-rule-promotion-records); unfinished
investigation goes in its linked draft. A Markdown record alone proves neither
validation nor approval.
