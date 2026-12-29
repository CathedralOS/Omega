# Exact optimization rules

Run `./target/release/xtask check-boundary` to compare this table with the Rust selection
vocabulary and the Omega catalog. Qualification saves the same comparison in
`optimization-inventory.json`. It checks selection metadata only. It gives no
credit for execution, semantic preservation, or optimality.
The [optimization contract](../../../../../wiki/spec/build/optimizations.md#exact-selection)
defines selection and promotion. `BuildPlan.optimizations` starts with the
rules marked `Default`. Rules marked `Experimental` require explicit selection.
Call `builder.optimizations.disable(Optimization::ControlFlowCleanup)` to
disable one rule or `builder.optimizations.disable_all()` for an empty set.
See the
[native search inventory](../../psi-to-code/optimization_inventory.md).
There is no debug/release bundle and no `O0`, `O1`, `O2`, or `O3` alias.

## Exact rule inventory

<!-- exact-rule-inventory:start -->
| Exact rule | Phase | Applicability | Status | Owner review |
| --- | --- | --- | --- | --- |
| `ControlFlowCleanup` | Psi | Target-independent | Default | Required |
| `SparseConditionalConstantPropagation` | Psi | Target-independent | Default | Required |
| `CopyPropagation` | Psi | Target-independent | Default | Required |
| `GlobalValueNumbering` | Psi | Target-independent | Default | Required |
| `DeadPureScalarElimination` | Psi | Target-independent | Default | Required |
| `ProofCheckElision` | Psi | Target-independent | Default | Required |
| `SelectedIncomingU12ExactAddImmediate` | SelectedLowering | Target-independent | Experimental | Required |
| `X86RelaxConditionalBranchesToRel8` | FunctionRelativeLayout | x86-64 | Experimental | Required |
| `SelectedIncomingU12ExactSubtractImmediate` | SelectedLowering | Target-independent | Experimental | Required |
| `SharedEntryFixedViewCopyAfterCompareBeforeBranch` | AllocationRecovery | Target-independent | Experimental | Required |
| `ActiveResidentImmediateU64MultiUseRematerialization` | AllocationRecovery | Target-independent | Experimental | Required |
| `X86SelectXorZeroI64Materialization` | PostAllocationMachine | x86-64 | Experimental | Required |
| `SelectedIncomingU12CompareImmediate` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingLiteralExtensionElimination` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingU12Load8IndexedOffset` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingLiteralCopyMaterialization` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingU12ByteViewAddressOffset` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingExactDivideIdentityCopy` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingWrappingRemainderOneZeroMaterialization` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingBitwiseAndZeroMaterialization` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingBitwiseXorZeroIdentityCopy` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingWrappingAddZeroIdentityCopy` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingBitwiseAndOnesIdentityCopy` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingWrappingRemainderZeroDividendZeroMaterialization` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingExactDivideZeroDividendZeroMaterialization` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingSaturatingAddZeroIdentityCopy` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingSaturatingSubtractZeroIdentityCopy` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingSaturatingDivideOneIdentityCopy` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingSaturatingDivideZeroDividendZeroMaterialization` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingSaturatingSubtractZeroMinuendZeroMaterialization` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingSaturatingAddUpperBoundMaterialization` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingWrappingRemainderMinusOneZeroMaterialization` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedIncomingSaturatingSubtractUpperBoundSubtrahendZeroMaterialization` | SelectedLowering | Target-independent | Experimental | Required |
| `StateSpecialization` | Psi | Target-independent | Default | Required |
| `RepresentationSpecialization` | Psi | Target-independent | Default | Required |
| `SelectedSameBlockCopyI64Removal` | PreAllocation | Target-independent | Experimental | Required |
| `SelectedRedundantExtensionRemoval` | PreAllocation | Target-independent | Experimental | Required |
| `SelectedAddressOffsetFold` | PreAllocation | Target-independent | Experimental | Required |
| `SelectedConstantBooleanFold` | PreAllocation | Target-independent | Experimental | Required |
| `SelectedConstantBranchFold` | PreAllocation | Target-independent | Experimental | Required |
| `SelectedDeadCompareRemoval` | PreAllocation | Target-independent | Experimental | Required |
| `SelectedRedundantCompareRemoval` | PreAllocation | Target-independent | Experimental | Required |
| `SelectedEquivalentCompareRemoval` | PreAllocation | Target-independent | Experimental | Required |
| `LoopInvariantScalarMotion` | Psi | Target-independent | Default | Required |
| `SelectedCopiedCallOperandFold` | PreAllocation | Target-independent | Experimental | Required |
| `SelectedStoredLoadForwarding` | PreAllocation | Target-independent | Experimental | Required |
| `UnsignedPowerOfTwoRemainderMask` | TargetOperations | Target-independent | Default | Required |
| `X86ScaledIndexedLoad` | TargetOperations | x86-64 | Experimental | Required |
| `SelectedAcyclicCallInlining` | TargetOperations | Target-independent | Default | Required |
| `SelectedPackedVectorPromotion` | SelectedLowering | Target-independent | Default | Required |
| `X86ThreadDirectBranches` | FunctionRelativeLayout | x86-64 | Experimental | Required |
| `X86ElideFallthroughJumps` | FunctionRelativeLayout | x86-64 | Experimental | Required |
| `SelectedReductionReassociation` | SelectedLowering | Target-independent | Experimental | Required |
| `SelectedPressureAwareScheduling` | SelectedLowering | Target-independent | Experimental | Required |
| `AdvancedSpillRecovery` | AllocationRecovery | Target-independent | Experimental | Required |
| `RematerializationAlternatives` | AllocationRecovery | Target-independent | Experimental | Required |
| `SimultaneousObstructionCoverage` | AllocationRecovery | Target-independent | Experimental | Required |
| `SelectedBoundedExactExtraction` | SelectedLowering | x86-64 and AArch64 | Default | Required |
| `SelectedPlacementRevisiting` | SelectedLowering | x86-64 and AArch64 | Default | Required |
| `SelectedExtendedSearchBudget` | SelectedLowering | x86-64 and AArch64 | Experimental | Required |
| `SelectedRegionLookback` | SelectedLowering | x86-64 and AArch64 | Experimental | Required |
| `LoopFusion` | TargetOperations | Target-independent | Default | Required |
| `AutoVectorize` | TargetOperations | Target-independent | Default | Required |
| `PgoBlockLayout` | FunctionRelativeLayout | Target-independent | Default | Required |
| `PostAllocPeephole` | FunctionRelativeLayout | Target-independent | Default | Required |
| `SelectedScalarCleanup` | SelectedLowering | Target-independent | Default | Required |
| `LoopLengthHoisting` | TargetOperations | Target-independent | Default | Required |
| `InvariantBlockParameterElimination` | TargetOperations | Target-independent | Default | Required |
| `TargetTailCallOptimization` | TargetOperations | Target-independent | Default | Required |
| `TargetInstructionFusion` | TargetOperations | Target-independent | Default | Required |
| `TargetScalarCleanup` | TargetOperations | Target-independent | Default | Required |
| `WasmPostLoweringOptimizations` | TargetOperations | Target-independent | Default | Required |
| `InterproceduralRegisterAllocation` | AllocationRecovery | Target-independent | Experimental | Required |
| `ColdCallLiveRangeSplitting` | AllocationRecovery | Target-independent | Default | Required |
| `PostColoringCoalescing` | AllocationRecovery | Target-independent | Default | Required |
| `TailCallTrampolineBypass` | FunctionRelativeLayout | Target-independent | Default | Required |
| `SelectedLoopOptimization` | SelectedLowering | Target-independent | Experimental | Required |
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

Selecting an unsupported combination or a rule for the wrong target fails
before physical optimization. Catalog entries identify selectable names.
Each selected pass still checks the program and target it receives.

## Promotion rule

Changing a row from `Experimental` to `Recommended` or `Default` needs the
owner's decision and the evidence the public promotion contract asks for.
Completed records go in [exact-rule promotion records](README.md#exact-rule-promotion-records); unfinished
investigation goes in its linked draft. A Markdown record alone proves neither
validation nor approval.
