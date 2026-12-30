// Forward must-analysis of runtime and compile-time CPU ISA feature availability
// over a `SelectedFunction` control-flow graph.
//
// Mechanism:
// We start from the target's `TargetCpuFeaturePolicies` (`Guaranteed`, `Runtime`,
// `Disabled`) plus any optional function-entry established feature set, then run
// a monotone forward worklist fixpoint over reachable blocks. Within each block,
// we track virtual registers holding `RegisterOperation::CpuFeatureProbe(feature)`
// results through copies (`CopyI64`, boolean zero-extensions, `& 1`), inversions
// (`^ 1`, `CompareI64Zero` + `MaterializeBooleanEqual`), and flag-setting
// comparisons (`CompareI64Zero`, `CompareI64Immediate { 0 | 1 }`). Conditional
// branches (`ConditionalBranch`, `ConditionalBranchZero`, fused or flag-based)
// refine outgoing edges with the proven feature and its architectural implication
// closure. At CFG joins, available features are intersected across all reachable
// incoming edges so unguarded merges fall back to baseline.
//
// Fail-closed invariant:
// Any feature whose policy is `CpuFeaturePolicy::Disabled` (including features
// whose architectural implication closure contains a disabled prerequisite) is
// stripped at entry, on every edge refinement, and on every query. Unreachable
// or unknown blocks report no available features.

use register_model::RegisterClassId;
use selected_instructions::{
    RegisterOperation, SelectedBlock, SelectedBlockId, SelectedFunction, SelectedInstruction,
    SelectedInstructionKind, SelectedProgramContracts, SelectedSuccessor, SelectedTerminator,
    SelectedValueTransport, VirtualRegisterId, terminator_instruction, terminator_successors,
};
use semantic_vocabulary::{IntegerValue, MachineId};
use target::{
    Aarch64FeatureSet, Aarch64TargetFeature, CpuFeature, CpuFeaturePolicy, CpuFeatureSet,
    TargetCpuFeaturePolicies, X86FeatureSet, X86TargetFeature, target_cpu_feature_policies,
};

/// Proven available CPU features at a program point for one target architecture.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AvailableFeatures {
    X86_64(X86FeatureSet),
    Aarch64(Aarch64FeatureSet),
    None,
}

impl AvailableFeatures {
    pub const fn x86_features(self) -> X86FeatureSet {
        match self {
            Self::X86_64(features) => features,
            Self::Aarch64(_) | Self::None => X86FeatureSet::EMPTY,
        }
    }

    pub const fn aarch64_features(self) -> Aarch64FeatureSet {
        match self {
            Self::Aarch64(features) => features,
            Self::X86_64(_) | Self::None => Aarch64FeatureSet::EMPTY,
        }
    }

    pub fn contains(self, feature: CpuFeature) -> bool {
        match (self, feature) {
            (Self::X86_64(features), CpuFeature::X86_64(target_feature)) => {
                features.contains(target_feature)
            }
            (Self::Aarch64(features), CpuFeature::Aarch64(target_feature)) => {
                features.contains(target_feature)
            }
            (Self::X86_64(_), CpuFeature::Aarch64(_))
            | (Self::Aarch64(_), CpuFeature::X86_64(_))
            | (Self::None, _) => false,
        }
    }

    fn intersect(self, other: Self) -> Self {
        match (self, other) {
            (Self::X86_64(left), Self::X86_64(right)) => Self::X86_64(intersect_x86(left, right)),
            (Self::Aarch64(left), Self::Aarch64(right)) => {
                Self::Aarch64(intersect_aarch64(left, right))
            }
            (Self::None, Self::None)
            | (Self::X86_64(_), Self::Aarch64(_) | Self::None)
            | (Self::Aarch64(_), Self::X86_64(_) | Self::None)
            | (Self::None, Self::X86_64(_) | Self::Aarch64(_)) => Self::None,
        }
    }

    fn with_proven_feature(self, policies: TargetCpuFeaturePolicies, feature: CpuFeature) -> Self {
        // Fail closed: Disabled features (or features implying a disabled prerequisite)
        // and foreign-architecture features are never admitted.
        match policies.policy(feature) {
            Some(CpuFeaturePolicy::Guaranteed | CpuFeaturePolicy::Runtime) => {}
            Some(CpuFeaturePolicy::Disabled) | None => return self,
        }
        match (self, feature) {
            (Self::X86_64(current), CpuFeature::X86_64(target_feature)) => {
                let expanded =
                    current.union(X86FeatureSet::from_feature(target_feature).with_implied());
                Self::X86_64(strip_disabled_x86(policies, expanded))
            }
            (Self::Aarch64(current), CpuFeature::Aarch64(target_feature)) => {
                let expanded =
                    current.union(Aarch64FeatureSet::from_feature(target_feature).with_implied());
                Self::Aarch64(strip_disabled_aarch64(policies, expanded))
            }
            (Self::X86_64(_), CpuFeature::Aarch64(_))
            | (Self::Aarch64(_), CpuFeature::X86_64(_))
            | (Self::None, _) => self,
        }
    }
}

/// Result of forward must-analysis of CPU ISA feature availability over a `SelectedFunction`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeatureAvailability {
    policies: TargetCpuFeaturePolicies,
    /// Indexed by `SelectedBlockId.0`; `None` means the block is unreachable from `entry_block`.
    block_entry: Vec<Option<AvailableFeatures>>,
}

impl FeatureAvailability {
    pub const fn policies(&self) -> TargetCpuFeaturePolicies {
        self.policies
    }

    /// Returns the proven available features at entry to `block`, or `None` if
    /// `block` is unreachable from function entry or absent from the function.
    pub fn block_entry(&self, block: SelectedBlockId) -> Option<AvailableFeatures> {
        self.block_entry.get(block.0 as usize).copied().flatten()
    }

    /// Returns `true` iff `block` is reachable and `feature` is guaranteed available
    /// on every execution path reaching `block` without violating `Disabled` policy.
    pub fn is_available_at_block(&self, block: SelectedBlockId, feature: CpuFeature) -> bool {
        if matches!(
            self.policies.policy(feature),
            Some(CpuFeaturePolicy::Disabled) | None
        ) {
            return false;
        }
        self.block_entry(block)
            .is_some_and(|available| available.contains(feature))
    }

    /// Returns the proven available x86-64 feature set at entry to `block`
    /// (empty if unreachable or non-x86 target).
    pub fn x86_features_at_block(&self, block: SelectedBlockId) -> X86FeatureSet {
        self.block_entry(block)
            .map_or(X86FeatureSet::EMPTY, AvailableFeatures::x86_features)
    }

    /// Returns the proven available AArch64 feature set at entry to `block`
    /// (empty if unreachable or non-AArch64 target).
    pub fn aarch64_features_at_block(&self, block: SelectedBlockId) -> Aarch64FeatureSet {
        self.block_entry(block).map_or(
            Aarch64FeatureSet::EMPTY,
            AvailableFeatures::aarch64_features,
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProbeFact {
    /// Register holds `cpu_supports(feature)` when `negated == false`,
    /// or `!cpu_supports(feature)` when `negated == true`.
    Feature { feature: CpuFeature, negated: bool },
    /// Register does not have a single known feature-probe meaning.
    Unknown,
}

impl ProbeFact {
    fn invert(self) -> Self {
        match self {
            Self::Feature { feature, negated } => Self::Feature {
                feature,
                negated: !negated,
            },
            Self::Unknown => Self::Unknown,
        }
    }

    fn meet(self, other: Self) -> Self {
        if self == other { self } else { Self::Unknown }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FlagProbeState {
    None,
    /// Flags reflect comparing a probe register against `0` (`ZF == 1` iff `vreg == 0`).
    CompareZero(ProbeFact),
    /// Flags reflect comparing a probe register against `1` (`ZF == 1` iff `vreg == 1`).
    CompareOne(ProbeFact),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct BlockEntryState {
    features: AvailableFeatures,
    probe_facts: Vec<ProbeFact>,
}

/// Analyze CPU ISA feature availability across every reachable block in `function`
/// using only the build's `policies`.
pub fn analyze_feature_availability(
    function: &SelectedFunction,
    policies: TargetCpuFeaturePolicies,
) -> FeatureAvailability {
    analyze_feature_availability_with_entry(function, policies, None)
}

/// Analyze CPU ISA feature availability across every reachable block in `function`,
/// seeded with `policies` plus any additional function-entry established features
/// (e.g., from an enclosing caller contract). `Disabled` features in `policies`
/// always override `entry_established`.
pub fn analyze_feature_availability_with_entry(
    function: &SelectedFunction,
    policies: TargetCpuFeaturePolicies,
    entry_established: Option<CpuFeatureSet>,
) -> FeatureAvailability {
    let mut availability = FeatureAvailability {
        policies,
        block_entry: Vec::new(),
    };
    let mut worklist = Vec::new();
    refresh_feature_availability_into(
        &mut availability,
        &mut worklist,
        function,
        entry_established,
        false,
    );
    availability
}

/// Recompute CPU ISA feature availability into `target`, reusing its
/// `block_entry` buffer and `worklist` when no runtime feature probes exist.
/// When `known_no_probe` is `true`, the caller guarantees `function` contains
/// no `RegisterOperation::CpuFeatureProbe` instructions, skipping the scan.
pub fn refresh_feature_availability_into(
    target: &mut FeatureAvailability,
    worklist: &mut Vec<usize>,
    function: &SelectedFunction,
    entry_established: Option<CpuFeatureSet>,
    known_no_probe: bool,
) {
    let policies = target.policies;
    let initial_features = seed_entry_features(policies, entry_established);
    let has_probe = !known_no_probe
        && function.blocks.iter().any(|block| {
            block.instructions.iter().any(|instruction| {
                matches!(
                    instruction.kind,
                    SelectedInstructionKind::RegisterAccess {
                        operation: RegisterOperation::CpuFeatureProbe(_),
                    }
                )
            })
        });
    let block_count = function.blocks.len();
    let mut ids_are_positions = true;
    let mut block_table_len = 0usize;
    for (block_position, block) in function.blocks.iter().enumerate() {
        let block_slot = block.id.0 as usize;
        if block_slot != block_position {
            ids_are_positions = false;
        }
        if block_slot + 1 > block_table_len {
            block_table_len = block_slot + 1;
        }
    }
    let entry_block_slot = function.entry_block.0 as usize;
    if !has_probe && block_count == 1 && ids_are_positions && entry_block_slot == 0 {
        target.block_entry.clear();
        target.block_entry.push(Some(initial_features));
        return;
    }
    // Sparse block IDs need a position table. Keep it in the prefix of the
    // same worker allocation as the traversal stack. Dense IDs need no table.
    worklist.clear();
    if !ids_are_positions {
        worklist.resize(block_table_len, usize::MAX);
        for (block_position, block) in function.blocks.iter().enumerate() {
            worklist[block.id.0 as usize] = block_position;
        }
    }
    let stack_start = worklist.len();
    let resolve_block = |slot: usize, table: &[usize]| -> Option<usize> {
        if slot >= block_table_len {
            return None;
        }
        if ids_are_positions {
            Some(slot)
        } else {
            let pos = table[slot];
            (pos != usize::MAX).then_some(pos)
        }
    };
    if resolve_block(entry_block_slot, worklist).is_none() {
        target.block_entry.clear();
        target.block_entry.resize(block_table_len, None);
        return;
    }
    if !has_probe {
        // Without runtime feature probes, every reachable block observes the
        // exact entry feature set; skip vreg scans and `probe_facts` cloning.
        target.block_entry.clear();
        target.block_entry.resize(block_table_len, None);
        target.block_entry[entry_block_slot] = Some(initial_features);
        worklist.push(entry_block_slot);
        while worklist.len() > stack_start {
            let block_slot = worklist.pop().expect("queued block above the lookup table");
            let Some(block_position) = resolve_block(block_slot, worklist) else {
                continue;
            };
            let block = &function.blocks[block_position];
            for successor in terminator_successors(&block.terminator) {
                let target_slot = successor.block.0 as usize;
                if resolve_block(target_slot, worklist).is_some()
                    && target.block_entry[target_slot].is_none()
                {
                    target.block_entry[target_slot] = Some(initial_features);
                    worklist.push(target_slot);
                }
            }
        }
        return;
    }
    let vreg_table_len = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize + 1)
        .max()
        .unwrap_or(0);

    let mut entry_states: Vec<Option<BlockEntryState>> = vec![None; block_table_len];
    entry_states[entry_block_slot] = Some(BlockEntryState {
        features: initial_features,
        probe_facts: vec![ProbeFact::Unknown; vreg_table_len],
    });

    let mut queued = vec![false; block_table_len];
    worklist.push(entry_block_slot);
    queued[entry_block_slot] = true;

    while worklist.len() > stack_start {
        let block_slot = worklist.pop().expect("queued block above the lookup table");
        queued[block_slot] = false;
        let block_position =
            resolve_block(block_slot, worklist).expect("only reachable blocks are queued");
        let Some(state) = entry_states[block_slot].clone() else {
            continue;
        };
        let block = &function.blocks[block_position];
        let mut probe_facts = state.probe_facts;
        let mut flags = FlagProbeState::None;

        for instruction in &block.instructions {
            transfer_instruction(instruction, &mut probe_facts, &mut flags);
        }

        let outgoing = terminator_outgoing_refinements(block, &probe_facts, flags);
        for (successor, edge_feature) in outgoing {
            let target_slot = successor.block.0 as usize;
            if resolve_block(target_slot, worklist).is_none() {
                continue;
            }
            let edge_features = match edge_feature {
                Some(feature) => state.features.with_proven_feature(policies, feature),
                None => state.features,
            };
            let edge_probe_facts = apply_edge_bindings(&probe_facts, successor);

            let changed = match &mut entry_states[target_slot] {
                None => {
                    entry_states[target_slot] = Some(BlockEntryState {
                        features: edge_features,
                        probe_facts: edge_probe_facts,
                    });
                    true
                }
                Some(existing) => {
                    let merged_features = existing.features.intersect(edge_features);
                    let mut any_change = merged_features != existing.features;
                    existing.features = merged_features;
                    for (slot, incoming_fact) in
                        existing.probe_facts.iter_mut().zip(edge_probe_facts.iter())
                    {
                        let merged_fact = slot.meet(*incoming_fact);
                        if merged_fact != *slot {
                            *slot = merged_fact;
                            any_change = true;
                        }
                    }
                    any_change
                }
            };

            if changed && !queued[target_slot] {
                worklist.push(target_slot);
                queued[target_slot] = true;
            }
        }
    }

    target.block_entry.clear();
    target.block_entry.extend(
        entry_states
            .into_iter()
            .map(|state| state.map(|entry| entry.features)),
    );
}

fn seed_entry_features(
    policies: TargetCpuFeaturePolicies,
    entry_established: Option<CpuFeatureSet>,
) -> AvailableFeatures {
    match policies {
        TargetCpuFeaturePolicies::X86_64 { guaranteed, .. } => {
            let seeded = match entry_established {
                Some(CpuFeatureSet::X86_64(extra)) => guaranteed.union(extra).with_implied(),
                Some(CpuFeatureSet::Aarch64(_)) | None => guaranteed.with_implied(),
            };
            AvailableFeatures::X86_64(strip_disabled_x86(policies, seeded))
        }
        TargetCpuFeaturePolicies::Aarch64 { guaranteed, .. } => {
            let seeded = match entry_established {
                Some(CpuFeatureSet::Aarch64(extra)) => guaranteed.union(extra).with_implied(),
                Some(CpuFeatureSet::X86_64(_)) | None => guaranteed.with_implied(),
            };
            AvailableFeatures::Aarch64(strip_disabled_aarch64(policies, seeded))
        }
        TargetCpuFeaturePolicies::None => AvailableFeatures::None,
    }
}

fn strip_disabled_x86(
    policies: TargetCpuFeaturePolicies,
    features: X86FeatureSet,
) -> X86FeatureSet {
    let mut allowed = X86FeatureSet::EMPTY;
    for feature in features.iter() {
        if matches!(
            policies.policy(CpuFeature::X86_64(feature)),
            Some(CpuFeaturePolicy::Guaranteed | CpuFeaturePolicy::Runtime)
        ) {
            allowed = allowed.with(feature);
        }
    }
    allowed
}

fn strip_disabled_aarch64(
    policies: TargetCpuFeaturePolicies,
    features: Aarch64FeatureSet,
) -> Aarch64FeatureSet {
    let mut allowed = Aarch64FeatureSet::EMPTY;
    for feature in features.iter() {
        if matches!(
            policies.policy(CpuFeature::Aarch64(feature)),
            Some(CpuFeaturePolicy::Guaranteed | CpuFeaturePolicy::Runtime)
        ) {
            allowed = allowed.with(feature);
        }
    }
    allowed
}

fn intersect_x86(left: X86FeatureSet, right: X86FeatureSet) -> X86FeatureSet {
    let mut common = X86FeatureSet::EMPTY;
    for feature in X86TargetFeature::ALL {
        if left.contains(feature) && right.contains(feature) {
            common = common.with(feature);
        }
    }
    common
}

fn intersect_aarch64(left: Aarch64FeatureSet, right: Aarch64FeatureSet) -> Aarch64FeatureSet {
    let mut common = Aarch64FeatureSet::EMPTY;
    for feature in Aarch64TargetFeature::ALL {
        if left.contains(feature) && right.contains(feature) {
            common = common.with(feature);
        }
    }
    common
}

fn read_probe_fact(probe_facts: &[ProbeFact], register: VirtualRegisterId) -> ProbeFact {
    probe_facts
        .get(register.0 as usize)
        .copied()
        .unwrap_or(ProbeFact::Unknown)
}

fn write_probe_fact(probe_facts: &mut [ProbeFact], register: VirtualRegisterId, fact: ProbeFact) {
    if let Some(slot) = probe_facts.get_mut(register.0 as usize) {
        *slot = fact;
    }
}

fn single_use_and_def(
    instruction: &SelectedInstruction,
) -> Option<(VirtualRegisterId, VirtualRegisterId)> {
    let mut uses = instruction.vreg_uses();
    let input = uses.next()?;
    if uses.next().is_some() {
        return None;
    }
    let mut defs = instruction.vreg_defs();
    let output = defs.next()?;
    if defs.next().is_some() {
        return None;
    }
    Some((input, output))
}

fn single_def(instruction: &SelectedInstruction) -> Option<VirtualRegisterId> {
    let mut defs = instruction.vreg_defs();
    let output = defs.next()?;
    defs.next().is_none().then_some(output)
}

fn single_use(instruction: &SelectedInstruction) -> Option<VirtualRegisterId> {
    let mut uses = instruction.vreg_uses();
    let input = uses.next()?;
    uses.next().is_none().then_some(input)
}

fn immediate_as_u64(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(raw) => u64::try_from(raw).ok(),
        IntegerValue::Signed(raw) => u64::try_from(raw).ok(),
    }
}

fn transfer_instruction(
    instruction: &SelectedInstruction,
    probe_facts: &mut [ProbeFact],
    flags: &mut FlagProbeState,
) {
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog
    // for CPU feature probes, boolean copies/inversions, and flag-setting comparisons.
    #[allow(clippy::wildcard_enum_match_arm)]
    match instruction.kind {
        SelectedInstructionKind::RegisterAccess {
            operation: RegisterOperation::CpuFeatureProbe(feature),
        } => {
            *flags = FlagProbeState::None;
            if let Some(output) = single_def(instruction) {
                write_probe_fact(
                    probe_facts,
                    output,
                    ProbeFact::Feature {
                        feature,
                        negated: false,
                    },
                );
            } else {
                for defined in instruction.vreg_defs() {
                    write_probe_fact(probe_facts, defined, ProbeFact::Unknown);
                }
            }
        }
        SelectedInstructionKind::CopyI64 => {
            if let Some((input, output)) = single_use_and_def(instruction) {
                let fact = read_probe_fact(probe_facts, input);
                write_probe_fact(probe_facts, output, fact);
            } else {
                for defined in instruction.vreg_defs() {
                    write_probe_fact(probe_facts, defined, ProbeFact::Unknown);
                }
            }
            // Register-to-register `mov` preserves processor flags.
        }
        SelectedInstructionKind::ZeroExtendU8
        | SelectedInstructionKind::ZeroExtendU16
        | SelectedInstructionKind::ZeroExtendU32 => {
            if let Some((input, output)) = single_use_and_def(instruction) {
                let fact = read_probe_fact(probe_facts, input);
                write_probe_fact(probe_facts, output, fact);
            } else {
                for defined in instruction.vreg_defs() {
                    write_probe_fact(probe_facts, defined, ProbeFact::Unknown);
                }
            }
            // Zero-extension moves preserve flags on x86-64 and AArch64.
        }
        SelectedInstructionKind::BitwiseAndI64Immediate { mask: 1 } => {
            *flags = FlagProbeState::None;
            if let Some((input, output)) = single_use_and_def(instruction) {
                let fact = read_probe_fact(probe_facts, input);
                write_probe_fact(probe_facts, output, fact);
            } else {
                for defined in instruction.vreg_defs() {
                    write_probe_fact(probe_facts, defined, ProbeFact::Unknown);
                }
            }
        }
        SelectedInstructionKind::BitwiseXorI64Immediate { mask: 1 } => {
            *flags = FlagProbeState::None;
            if let Some((input, output)) = single_use_and_def(instruction) {
                let fact = read_probe_fact(probe_facts, input).invert();
                write_probe_fact(probe_facts, output, fact);
            } else {
                for defined in instruction.vreg_defs() {
                    write_probe_fact(probe_facts, defined, ProbeFact::Unknown);
                }
            }
        }
        SelectedInstructionKind::CompareI64Zero => {
            *flags = match single_use(instruction) {
                Some(input) => FlagProbeState::CompareZero(read_probe_fact(probe_facts, input)),
                None => FlagProbeState::None,
            };
        }
        SelectedInstructionKind::CompareI64Immediate { immediate } => {
            *flags = match (
                single_use(instruction),
                immediate_as_u64(immediate.into_integer_value()),
            ) {
                (Some(input), Some(0)) => {
                    FlagProbeState::CompareZero(read_probe_fact(probe_facts, input))
                }
                (Some(input), Some(1)) => {
                    FlagProbeState::CompareOne(read_probe_fact(probe_facts, input))
                }
                _ => FlagProbeState::None,
            };
        }
        SelectedInstructionKind::MaterializeBooleanEqual => {
            if let Some(output) = single_def(instruction) {
                let fact = match *flags {
                    FlagProbeState::CompareZero(source) => source.invert(),
                    FlagProbeState::CompareOne(source) => source,
                    FlagProbeState::None => ProbeFact::Unknown,
                };
                write_probe_fact(probe_facts, output, fact);
            }
        }
        SelectedInstructionKind::MaterializeBooleanNotEqual => {
            if let Some(output) = single_def(instruction) {
                let fact = match *flags {
                    FlagProbeState::CompareZero(source) => source,
                    FlagProbeState::CompareOne(source) => source.invert(),
                    FlagProbeState::None => ProbeFact::Unknown,
                };
                write_probe_fact(probe_facts, output, fact);
            }
        }
        _ => {
            *flags = FlagProbeState::None;
            for defined in instruction.vreg_defs() {
                write_probe_fact(probe_facts, defined, ProbeFact::Unknown);
            }
        }
    }
}

fn terminator_outgoing_refinements<'block>(
    block: &'block SelectedBlock,
    probe_facts: &[ProbeFact],
    flags: FlagProbeState,
) -> Vec<(&'block SelectedSuccessor, Option<CpuFeature>)> {
    match &block.terminator {
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        }
        | SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } => {
            let (nonzero_feature, zero_feature) =
                branch_edge_features(instruction, probe_facts, flags);
            vec![(when_nonzero, nonzero_feature), (when_zero, zero_feature)]
        }
        SelectedTerminator::Jump { successor, .. } => vec![(successor, None)],
        SelectedTerminator::ConditionalBranchU64LessThan { .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
        | SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => terminator_successors(&block.terminator)
            .into_iter()
            .map(|successor| (successor, None))
            .collect(),
    }
}

/// Returns `(proven_when_nonzero, proven_when_zero)` for a conditional branch terminator.
fn branch_edge_features(
    instruction: &SelectedInstruction,
    probe_facts: &[ProbeFact],
    flags: FlagProbeState,
) -> (Option<CpuFeature>, Option<CpuFeature>) {
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog
    // for zero/nonzero conditional branch instructions.
    #[allow(clippy::wildcard_enum_match_arm)]
    match instruction.kind {
        SelectedInstructionKind::BranchIfNonZeroI64 | SelectedInstructionKind::BranchIfZeroI64 => {
            let Some(condition_register) = single_use(instruction) else {
                return (None, None);
            };
            split_zero_comparison(read_probe_fact(probe_facts, condition_register))
        }
        SelectedInstructionKind::ConditionalBranchNonZero
        | SelectedInstructionKind::ConditionalBranchZero => match flags {
            FlagProbeState::CompareZero(fact) => split_zero_comparison(fact),
            // For `cmp reg, 1`: `ZF == 1` (`when_zero` / equal) means `reg == 1` (true).
            FlagProbeState::CompareOne(fact) => {
                let (when_true, when_false) = split_zero_comparison(fact);
                (when_false, when_true)
            }
            FlagProbeState::None => (None, None),
        },
        _ => (None, None),
    }
}

fn split_zero_comparison(fact: ProbeFact) -> (Option<CpuFeature>, Option<CpuFeature>) {
    match fact {
        ProbeFact::Feature {
            feature,
            negated: false,
        } => (Some(feature), None),
        ProbeFact::Feature {
            feature,
            negated: true,
        } => (None, Some(feature)),
        ProbeFact::Unknown => (None, None),
    }
}

fn apply_edge_bindings(probe_facts: &[ProbeFact], successor: &SelectedSuccessor) -> Vec<ProbeFact> {
    let mut updated = probe_facts.to_vec();
    for binding in &successor.bindings {
        match binding.transport {
            SelectedValueTransport::Registers {
                argument,
                parameter,
            } => {
                // Read from pre-binding `probe_facts` to preserve parallel-copy semantics.
                let transferred = read_probe_fact(probe_facts, argument);
                write_probe_fact(&mut updated, parameter, transferred);
            }
            SelectedValueTransport::Unused => {}
        }
    }
    updated
}

/// Computes for each function in `functions` whether every valid execution
/// entering that function is guaranteed to be running on an x86-64 CPU with
/// `X86TargetFeature::Avx` support.
///
/// A function's entry is AVX-proven when any of the following holds:
/// 1. Static deployment features (`contracts.x86_deployment_features()`) imply `Avx`.
/// 2. Its entry block unconditionally executes a 256-bit `vec256_class` instruction
///    before any call or trapping instruction.
/// 3. It is strictly internal (not an entry root, exported symbol, asm entry, or
///    indirect `Callable` target, and has at least one internal caller) and every
///    direct internal call/tail-call site targeting it executes in an AVX-proven
///    context (from an AVX-proven caller, under a dominating `cpu_supports(Avx/Avx2)`
///    guard via `FeatureAvailability`, or after a `vec256_class` instruction in the
///    same basic block).
///
/// Used identically by both `vector_promotion` (selective internal `vzeroupper`)
/// and frame-protocol/post-alloc lowering (VEX `vmovups` Win64 callee saves and
/// full-function VEX-128 promotion).
pub fn compute_x86_entry_avx_proven<F: std::borrow::Borrow<SelectedFunction> + Sync>(
    functions: &[F],
    contracts: Option<&SelectedProgramContracts>,
    vec256_class: Option<RegisterClassId>,
) -> Vec<bool> {
    compute_entry_proof(
        functions.iter().map(std::borrow::Borrow::borrow),
        contracts,
        X86TargetFeature::Avx,
        vec256_class,
    )
}

/// A private helper may use a wider ISA only if every incoming edge proves it.
/// Merely using a YMM register proves nothing about AVX-512.
pub fn compute_x86_entry_feature<F: std::borrow::Borrow<SelectedFunction> + Sync>(
    functions: &[F],
    contracts: &SelectedProgramContracts,
    feature: X86TargetFeature,
) -> Vec<bool> {
    compute_entry_proof(
        functions.iter().map(std::borrow::Borrow::borrow),
        Some(contracts),
        feature,
        None,
    )
}

/// Batch version of `compute_x86_entry_feature` that builds the call graph and
/// runs per-probed-function feature availability once across all `requested` features.
pub fn compute_x86_entry_features<F: std::borrow::Borrow<SelectedFunction> + Sync>(
    functions: &[F],
    contracts: &SelectedProgramContracts,
    requested: &[X86TargetFeature],
) -> Vec<X86FeatureSet> {
    let function_count = functions.len();
    let mut entries = vec![X86FeatureSet::EMPTY; function_count];
    if function_count == 0 || requested.is_empty() {
        return entries;
    }
    let deployment_features = contracts.x86_deployment_features().with_implied();
    let needed: Vec<X86TargetFeature> = requested
        .iter()
        .copied()
        .filter(|&feature| !deployment_features.contains(feature))
        .collect();
    if needed.is_empty() {
        return entries;
    }

    let analysis = X86DispatchAnalysis::new(Some(contracts), None);
    let summaries: Vec<_> = functions
        .iter()
        .map(|function| analysis.summarize(function.borrow()))
        .collect();
    let probes = summaries
        .iter()
        .fold(X86FeatureSet::EMPTY, |set, summary| {
            set.union(summary.probes)
        })
        .with_implied();
    let graph = DispatchGraph::new(&summaries, Some(contracts));
    for feature in needed
        .into_iter()
        .filter(|&feature| probes.contains(feature))
    {
        let feature_set = X86FeatureSet::from_feature(feature).with_implied();
        for (entry, proven) in entries.iter_mut().zip(graph.prove(feature)) {
            if proven {
                *entry = entry.union(feature_set);
            }
        }
    }
    entries
}

/// Frame planning consumes the paged function roster in place.
pub fn frame_avx_entries(
    functions: &selected_instructions::SelectedFunctions,
    contracts: Option<&SelectedProgramContracts>,
    vec256_class: Option<RegisterClassId>,
) -> Vec<bool> {
    compute_entry_proof(
        functions.iter(),
        contracts,
        X86TargetFeature::Avx,
        vec256_class,
    )
}

fn compute_entry_proof<'a>(
    functions: impl ExactSizeIterator<Item = &'a SelectedFunction>,
    contracts: Option<&SelectedProgramContracts>,
    feature: X86TargetFeature,
    vec256_class: Option<RegisterClassId>,
) -> Vec<bool> {
    let function_count = functions.len();
    if function_count == 0 {
        return Vec::new();
    }
    let deployment_features = contracts
        .map(|program| program.x86_deployment_features().with_implied())
        .unwrap_or(X86FeatureSet::EMPTY);
    if deployment_features.contains(feature) {
        return vec![true; function_count];
    }

    let analysis = X86DispatchAnalysis::new(contracts, vec256_class);
    let summaries: Vec<_> = functions
        .map(|function| analysis.summarize(function))
        .collect();
    DispatchGraph::new(&summaries, contracts).prove(feature)
}

/// The call-site guards outlive the local CFG analysis. Vector execution is
/// evidence only for AVX frame protocols, never for wide instruction selection.
pub struct X86DispatchSummary {
    machine: MachineId,
    probes: X86FeatureSet,
    entry_proof: bool,
    outgoing: Vec<(MachineId, X86FeatureSet, bool)>,
}

impl X86DispatchSummary {
    pub fn machine(&self) -> MachineId {
        self.machine
    }

    /// Exact summary for a function statically proved to have neither x86 CPUID
    /// feature probes nor 256-bit vector operations when AVX is not globally
    /// enabled by deployment features.
    pub fn without_probes_or_wide(
        machine: MachineId,
        direct_callees: impl IntoIterator<Item = MachineId>,
    ) -> Self {
        Self {
            machine,
            probes: X86FeatureSet::EMPTY,
            entry_proof: false,
            outgoing: direct_callees
                .into_iter()
                .map(|callee| (callee, X86FeatureSet::EMPTY, false))
                .collect(),
        }
    }
}

pub struct X86DispatchAnalysis {
    policies: Option<TargetCpuFeaturePolicies>,
    vec256_class: Option<RegisterClassId>,
}

impl X86DispatchAnalysis {
    pub fn new(
        contracts: Option<&SelectedProgramContracts>,
        vec256_class: Option<RegisterClassId>,
    ) -> Self {
        let deployment_features = contracts.map_or(X86FeatureSet::EMPTY, |program| {
            program.x86_deployment_features().with_implied()
        });
        let profile = contracts
            .and_then(|program| program.profile())
            .unwrap_or(target::TargetProfile::LinuxX64);
        let policies = target_cpu_feature_policies(profile, deployment_features, &[])
            .ok()
            .flatten();

        Self {
            policies,
            vec256_class,
        }
    }

    pub fn summarize(&self, function: &SelectedFunction) -> X86DispatchSummary {
        let Self {
            policies,
            vec256_class,
        } = *self;
        let has_vec256_vreg = vec256_class.is_some_and(|class| {
            function
                .virtual_registers
                .iter()
                .any(|register| register.class == class)
        });
        let vec256_vregs = has_vec256_vreg
            .then(|| vec256_class.map(|class| build_vec256_vreg_mask(function, class)))
            .flatten();
        let entry_proof = vec256_vregs
            .as_deref()
            .is_some_and(|mask| entry_block_unconditionally_executes_vec256(function, mask));

        let mut probes = X86FeatureSet::EMPTY;
        for block in &function.blocks {
            for instruction in &block.instructions {
                if let SelectedInstructionKind::RegisterAccess {
                    operation: RegisterOperation::CpuFeatureProbe(CpuFeature::X86_64(feature)),
                } = instruction.kind
                {
                    probes = probes.with(feature);
                }
            }
        }
        let availability = (!probes.is_empty())
            .then_some(policies)
            .flatten()
            .map(|resolved| analyze_feature_availability(function, resolved));

        let mut outgoing_calls = Vec::new();
        for block in &function.blocks {
            let guarded = availability.as_ref().map_or(X86FeatureSet::EMPTY, |facts| {
                facts.x86_features_at_block(block.id)
            });
            let mut saw_vec256_in_block = false;
            for instruction in &block.instructions {
                if let Some(target_machine) = direct_call_machine(&instruction.kind) {
                    outgoing_calls.push((target_machine, guarded, saw_vec256_in_block));
                }
                if let Some(mask) = vec256_vregs.as_deref()
                    && instruction_uses_vec256(instruction, mask)
                {
                    saw_vec256_in_block = true;
                }
            }
            let terminator_inst = terminator_instruction(&block.terminator);
            if let Some(target_machine) = direct_call_machine(&terminator_inst.kind) {
                outgoing_calls.push((target_machine, guarded, saw_vec256_in_block));
            }
        }
        X86DispatchSummary {
            machine: function.machine,
            probes,
            entry_proof,
            outgoing: outgoing_calls,
        }
    }
}

pub fn dispatch_entries(
    summaries: &[X86DispatchSummary],
    contracts: &SelectedProgramContracts,
) -> Vec<X86FeatureSet> {
    use X86TargetFeature::{Avx, Avx2, Avx512Vnni, Avx512bw, Avx512f};
    let deployment = contracts.x86_deployment_features().with_implied();
    let mut entries = vec![deployment; summaries.len()];
    let graph = DispatchGraph::new(summaries, Some(contracts));
    for feature in [Avx, Avx2, Avx512f, Avx512bw, Avx512Vnni] {
        if !deployment.contains(feature) {
            for (entry, proven) in entries.iter_mut().zip(graph.prove(feature)) {
                if proven {
                    *entry = entry.with(feature);
                }
            }
        }
    }
    entries
}

struct DispatchGraph {
    offsets: Vec<usize>,
    calls: Vec<(usize, X86FeatureSet)>,
    entry_vector: Vec<bool>,
    externally_entered: Vec<bool>,
}

impl DispatchGraph {
    fn new(summaries: &[X86DispatchSummary], contracts: Option<&SelectedProgramContracts>) -> Self {
        let function_count = summaries.len();
        let lookup_index = if summaries.is_sorted_by_key(|func| func.machine) {
            None
        } else {
            let mut index: Vec<(MachineId, usize)> = summaries
                .iter()
                .enumerate()
                .map(|(position, func)| (func.machine, position))
                .collect();
            index.sort_unstable_by_key(|&(machine, _)| machine);
            Some(index)
        };
        let lookup_machine = |machine: MachineId| -> Option<usize> {
            if let Some(index) = lookup_index.as_deref() {
                index
                    .binary_search_by_key(&machine, |&(candidate, _)| candidate)
                    .ok()
                    .map(|position| index[position].1)
            } else {
                summaries
                    .binary_search_by_key(&machine, |func| func.machine)
                    .ok()
            }
        };

        let mut offsets = Vec::with_capacity(function_count + 1);
        let mut calls = Vec::new();
        let mut entry_vector = Vec::with_capacity(function_count);
        let mut has_internal_caller = vec![false; function_count];
        for summary in summaries {
            offsets.push(calls.len());
            entry_vector.push(summary.entry_proof);
            for &(machine, guards, vector) in &summary.outgoing {
                if let Some(callee) = lookup_machine(machine) {
                    has_internal_caller[callee] = true;
                    calls.push((
                        callee,
                        if vector {
                            guards.with(X86TargetFeature::Avx)
                        } else {
                            guards
                        },
                    ));
                }
            }
        }
        offsets.push(calls.len());

        let mut externally_entered = vec![true; function_count];
        if let Some(program_contracts) = contracts
            && let Some(execution) = program_contracts.execution()
        {
            let roots = &execution.callable_invocations().roots;
            for (function_index, function) in summaries.iter().enumerate() {
                let is_external = program_contracts
                    .requires_entry_integer_normalization(function.machine)
                    || roots.binary_search(&function.machine).is_ok()
                    || function.machine == execution.roots().entry
                    || !has_internal_caller[function_index]
                    || program_contracts
                        .function_abi(function.machine)
                        .is_some_and(|abi| {
                            abi.assembly_verbatim
                                || abi.assembly_hardware_entry.is_some()
                                || abi.assembly_return.is_some()
                        });
                externally_entered[function_index] = is_external;
            }
        }

        Self {
            offsets,
            calls,
            entry_vector,
            externally_entered,
        }
    }

    // Greatest fixpoint. Remove an entry proof whenever an unguarded
    // incoming edge loses its caller proof. Each edge is visited at most once.
    fn prove(&self, feature: X86TargetFeature) -> Vec<bool> {
        let local = |index: usize| feature == X86TargetFeature::Avx && self.entry_vector[index];
        let mut worklist = Vec::new();
        let mut proven: Vec<_> = self
            .externally_entered
            .iter()
            .enumerate()
            .map(|(index, external)| {
                let established = !external || local(index);
                if !established {
                    worklist.push(index);
                }
                established
            })
            .collect();
        while let Some(caller) = worklist.pop() {
            for &(callee, guards) in &self.calls[self.offsets[caller]..self.offsets[caller + 1]] {
                if proven[callee] && !local(callee) && !guards.contains(feature) {
                    proven[callee] = false;
                    worklist.push(callee);
                }
            }
        }
        proven
    }
}

fn direct_call_machine(kind: &SelectedInstructionKind) -> Option<MachineId> {
    #[allow(clippy::wildcard_enum_match_arm)]
    match *kind {
        SelectedInstructionKind::CallUnit { target }
        | SelectedInstructionKind::CallScalar { target }
        | SelectedInstructionKind::CallAggregate { target }
        | SelectedInstructionKind::InvokeNoNormal { target }
        | SelectedInstructionKind::TailCall { target } => target.machine(),
        _ => None,
    }
}

fn build_vec256_vreg_mask(function: &SelectedFunction, vec256_class: RegisterClassId) -> Vec<bool> {
    let max_vreg = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize)
        .max()
        .map_or(0, |max| max + 1);
    let mut mask = vec![false; max_vreg];
    for register in &function.virtual_registers {
        if register.class == vec256_class {
            mask[register.id.0 as usize] = true;
        }
    }
    mask
}

fn instruction_uses_vec256(instruction: &SelectedInstruction, vec256_vregs: &[bool]) -> bool {
    instruction.operands.iter().any(|operand| {
        vec256_vregs
            .get(operand.virtual_register.0 as usize)
            .copied()
            .unwrap_or(false)
    })
}

fn instruction_may_exit_or_call(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CallUnit { .. }
            | SelectedInstructionKind::CallScalar { .. }
            | SelectedInstructionKind::CallAggregate { .. }
            | SelectedInstructionKind::InvokeNoNormal { .. }
            | SelectedInstructionKind::TailCall { .. }
            | SelectedInstructionKind::NormalizedForeignCall { .. }
            | SelectedInstructionKind::HostedWriteByteI32 { .. }
            | SelectedInstructionKind::HostedExitProcessI32
            | SelectedInstructionKind::Crash
    )
}

fn entry_block_unconditionally_executes_vec256(
    function: &SelectedFunction,
    vec256_vregs: &[bool],
) -> bool {
    let Some(entry_block) = function.block(function.entry_block).or_else(|| {
        function
            .blocks
            .iter()
            .find(|block| block.id == function.entry_block)
    }) else {
        return false;
    };
    for instruction in &entry_block.instructions {
        if instruction_uses_vec256(instruction, vec256_vregs) {
            return true;
        }
        if instruction_may_exit_or_call(&instruction.kind) {
            return false;
        }
    }
    false
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        SelectedBlocks, SelectedFunctionContracts, SelectedInstructionId,
        SelectedInstructionProvenance, SelectedInstructionProvenanceData, SelectedOperand,
        SelectedSuccessorRole, VirtualRegister, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::target_cpu_feature_policies;
    use target_vocabulary::TerminalPsiProvenance;

    fn block_id(raw: u32) -> SelectedBlockId {
        SelectedBlockId(raw)
    }

    fn source_block(raw: u64) -> BlockId {
        BlockId::new(raw).unwrap()
    }

    fn u64_scalar() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn vreg(raw: u32) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(raw),
            scalar_type: u64_scalar(),
            class: RegisterClassId(0),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(raw),
                source_value: ValueId::new(u64::from(raw) + 1).unwrap(),
            },
            entry_fixed_view: None,
            definition_site: None,
        }
    }

    fn operand(index: u16, register: u32, access: RegisterOperandAccess) -> SelectedOperand {
        SelectedOperand {
            operand: index,
            virtual_register: VirtualRegisterId(register),
            access,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn empty_provenance() -> SelectedInstructionProvenance {
        SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            operations: Vec::new(),
            edges: Vec::new(),
            work: Vec::new(),
            obligations: Vec::new(),
            values: Vec::new(),
        })
    }

    fn instruction(
        id: u32,
        kind: SelectedInstructionKind,
        operands: Vec<SelectedOperand>,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: empty_provenance(),
        }
    }

    fn successor(target: u32) -> SelectedSuccessor {
        SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(u64::from(target) + 1).unwrap()),
            block: block_id(target),
            source_target: source_block(u64::from(target) + 1),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        }
    }

    fn return_terminator(id: u32) -> SelectedTerminator {
        SelectedTerminator::Return {
            instruction: instruction(id, SelectedInstructionKind::ReturnUnit, Vec::new()),
            psi_return_edge: EdgeId::new(99).unwrap(),
        }
    }

    fn jump_terminator(id: u32, target: u32) -> SelectedTerminator {
        SelectedTerminator::Jump {
            instruction: instruction(id, SelectedInstructionKind::Jump, Vec::new()),
            successor: successor(target),
        }
    }

    fn build_function(vreg_count: u32, blocks: Vec<SelectedBlock>) -> SelectedFunction {
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: std::sync::Arc::from([]),
                    edges: std::sync::Arc::from([]),
                },
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: (0..vreg_count).map(vreg).collect(),
            }),
            entry_block: block_id(0),
            blocks: SelectedBlocks::from(blocks),
        }
    }

    fn baseline_x86_policies() -> TargetCpuFeaturePolicies {
        target_cpu_feature_policies(target::TargetProfile::LinuxX64, X86FeatureSet::EMPTY, &[])
            .unwrap()
            .unwrap()
    }

    #[test]
    fn guarded_feature_includes_prerequisites_and_stops_at_an_unguarded_join() {
        for (probe, implied) in [
            (X86TargetFeature::Avx2, X86TargetFeature::Avx),
            (X86TargetFeature::Avx512bw, X86TargetFeature::Avx512f),
        ] {
            guarded_feature(probe, implied);
        }
    }

    fn guarded_feature(probe: X86TargetFeature, implied: X86TargetFeature) {
        let tested = CpuFeature::X86_64(probe);
        let prerequisite = CpuFeature::X86_64(implied);
        let sse2 = CpuFeature::X86_64(X86TargetFeature::Sse2);

        let function = guarded_function(probe);
        let availability = analyze_feature_availability(&function, baseline_x86_policies());

        assert!(availability.is_available_at_block(block_id(0), sse2));
        assert!(!availability.is_available_at_block(block_id(0), tested));

        // Taken branch establishes the tested feature and its prerequisite.
        assert!(availability.is_available_at_block(block_id(1), tested));
        assert!(availability.is_available_at_block(block_id(1), prerequisite));

        // Fallback branch remains at baseline.
        assert!(!availability.is_available_at_block(block_id(2), tested));
        assert!(availability.is_available_at_block(block_id(2), sse2));

        // The unguarded predecessor removes both additional features.
        assert!(!availability.is_available_at_block(block_id(3), tested));
        assert!(!availability.is_available_at_block(block_id(3), prerequisite));
        assert!(availability.is_available_at_block(block_id(3), sse2));
    }

    pub(crate) fn guarded_function(probe: X86TargetFeature) -> SelectedFunction {
        let tested = CpuFeature::X86_64(probe);
        // bb0: r0 = CpuFeatureProbe(probe); CompareI64Zero(r0); branch -> bb1 (tested), bb2 (fallback)
        // bb1: jump bb3
        // bb2: jump bb3
        // bb3: return (unguarded join -> falls back to baseline)
        build_function(
            1,
            vec![
                SelectedBlock {
                    id: block_id(0),
                    origin: selected_instructions::SelectedBlockOrigin::Source(source_block(1)),
                    instructions: vec![
                        instruction(
                            0,
                            SelectedInstructionKind::RegisterAccess {
                                operation: RegisterOperation::CpuFeatureProbe(tested),
                            },
                            vec![operand(0, 0, RegisterOperandAccess::Def)],
                        ),
                        instruction(
                            1,
                            SelectedInstructionKind::CompareI64Zero,
                            vec![operand(0, 0, RegisterOperandAccess::Use)],
                        ),
                    ],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: instruction(
                            2,
                            SelectedInstructionKind::ConditionalBranchNonZero,
                            Vec::new(),
                        ),
                        when_nonzero: successor(1),
                        when_zero: successor(2),
                    },
                },
                SelectedBlock {
                    id: block_id(1),
                    origin: selected_instructions::SelectedBlockOrigin::Source(source_block(2)),
                    instructions: Vec::new(),
                    terminator: jump_terminator(3, 3),
                },
                SelectedBlock {
                    id: block_id(2),
                    origin: selected_instructions::SelectedBlockOrigin::Source(source_block(3)),
                    instructions: Vec::new(),
                    terminator: jump_terminator(4, 3),
                },
                SelectedBlock {
                    id: block_id(3),
                    origin: selected_instructions::SelectedBlockOrigin::Source(source_block(4)),
                    instructions: Vec::new(),
                    terminator: return_terminator(5),
                },
            ],
        )
    }

    #[test]
    fn copy_and_inversion_flip_branch_polarity_and_loop_backedge_retains_avx2() {
        let avx2 = CpuFeature::X86_64(X86TargetFeature::Avx2);

        // bb0: r0 = CpuFeatureProbe(Avx2); r1 = CopyI64(r0); CompareI64Zero(r1);
        //      r2 = MaterializeBooleanEqual (i.e. !avx2); BranchIfZeroI64(r2) -> bb1 (avx2 loop), bb2 (fallback)
        // bb1 (loop header): ConditionalBranchNonZero -> bb1 (backedge) or bb2 (exit)
        // bb2: return
        let function = build_function(
            3,
            vec![
                SelectedBlock {
                    id: block_id(0),
                    origin: selected_instructions::SelectedBlockOrigin::Source(source_block(1)),
                    instructions: vec![
                        instruction(
                            0,
                            SelectedInstructionKind::RegisterAccess {
                                operation: RegisterOperation::CpuFeatureProbe(avx2),
                            },
                            vec![operand(0, 0, RegisterOperandAccess::Def)],
                        ),
                        instruction(
                            1,
                            SelectedInstructionKind::CopyI64,
                            vec![
                                operand(0, 0, RegisterOperandAccess::Use),
                                operand(1, 1, RegisterOperandAccess::Def),
                            ],
                        ),
                        instruction(
                            2,
                            SelectedInstructionKind::CompareI64Zero,
                            vec![operand(0, 1, RegisterOperandAccess::Use)],
                        ),
                        instruction(
                            3,
                            SelectedInstructionKind::MaterializeBooleanEqual,
                            vec![operand(0, 2, RegisterOperandAccess::Def)],
                        ),
                    ],
                    terminator: SelectedTerminator::ConditionalBranchZero {
                        instruction: instruction(
                            4,
                            SelectedInstructionKind::BranchIfZeroI64,
                            vec![operand(0, 2, RegisterOperandAccess::Use)],
                        ),
                        when_zero: successor(1),
                        when_nonzero: successor(2),
                    },
                },
                SelectedBlock {
                    id: block_id(1),
                    origin: selected_instructions::SelectedBlockOrigin::Source(source_block(2)),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: instruction(
                            5,
                            SelectedInstructionKind::ConditionalBranchNonZero,
                            Vec::new(),
                        ),
                        when_nonzero: successor(1),
                        when_zero: successor(2),
                    },
                },
                SelectedBlock {
                    id: block_id(2),
                    origin: selected_instructions::SelectedBlockOrigin::Source(source_block(3)),
                    instructions: Vec::new(),
                    terminator: return_terminator(6),
                },
            ],
        );

        let availability = analyze_feature_availability(&function, baseline_x86_policies());

        // Loop header bb1 is dominated by !(!avx2) == avx2 and retains AVX2 across its self-loop.
        assert!(availability.is_available_at_block(block_id(1), avx2));
        // Exit bb2 merges fallback path and loop exit -> baseline only.
        assert!(!availability.is_available_at_block(block_id(2), avx2));
    }

    #[test]
    fn disabled_policy_always_refuses_feature_even_inside_probe_or_entry_seed() {
        let avx2 = CpuFeature::X86_64(X86TargetFeature::Avx2);
        let avx512f = CpuFeature::X86_64(X86TargetFeature::Avx512f);
        let policies = target_cpu_feature_policies(
            target::TargetProfile::LinuxX64,
            X86FeatureSet::EMPTY,
            &[(avx2, CpuFeaturePolicy::Disabled)],
        )
        .unwrap()
        .unwrap();

        let function = build_function(
            1,
            vec![
                SelectedBlock {
                    id: block_id(0),
                    origin: selected_instructions::SelectedBlockOrigin::Source(source_block(1)),
                    instructions: vec![instruction(
                        0,
                        SelectedInstructionKind::RegisterAccess {
                            operation: RegisterOperation::CpuFeatureProbe(avx2),
                        },
                        vec![operand(0, 0, RegisterOperandAccess::Def)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: instruction(
                            1,
                            SelectedInstructionKind::BranchIfNonZeroI64,
                            vec![operand(0, 0, RegisterOperandAccess::Use)],
                        ),
                        when_nonzero: successor(1),
                        when_zero: successor(2),
                    },
                },
                SelectedBlock {
                    id: block_id(1),
                    origin: selected_instructions::SelectedBlockOrigin::Source(source_block(2)),
                    instructions: Vec::new(),
                    terminator: return_terminator(2),
                },
                SelectedBlock {
                    id: block_id(2),
                    origin: selected_instructions::SelectedBlockOrigin::Source(source_block(3)),
                    instructions: Vec::new(),
                    terminator: return_terminator(3),
                },
            ],
        );

        let availability = analyze_feature_availability_with_entry(
            &function,
            policies,
            Some(CpuFeatureSet::X86_64(X86FeatureSet::from_feature(
                X86TargetFeature::Avx512f,
            ))),
        );

        assert!(!availability.is_available_at_block(block_id(0), avx2));
        assert!(!availability.is_available_at_block(block_id(0), avx512f));
        assert!(!availability.is_available_at_block(block_id(1), avx2));
        assert!(!availability.is_available_at_block(block_id(1), avx512f));
    }

    #[test]
    fn guaranteed_policy_and_entry_contract_seed_features_without_probe() {
        let avx2 = CpuFeature::X86_64(X86TargetFeature::Avx2);
        let fma3 = CpuFeature::X86_64(X86TargetFeature::Fma3);
        let guaranteed_policies = target_cpu_feature_policies(
            target::TargetProfile::LinuxX64,
            X86FeatureSet::EMPTY,
            &[(avx2, CpuFeaturePolicy::Guaranteed)],
        )
        .unwrap()
        .unwrap();

        let function = build_function(
            0,
            vec![SelectedBlock {
                id: block_id(0),
                origin: selected_instructions::SelectedBlockOrigin::Source(source_block(1)),
                instructions: Vec::new(),
                terminator: return_terminator(0),
            }],
        );

        let guaranteed_only = analyze_feature_availability(&function, guaranteed_policies);
        assert!(guaranteed_only.is_available_at_block(block_id(0), avx2));
        assert!(!guaranteed_only.is_available_at_block(block_id(0), fma3));

        let with_entry_fma = analyze_feature_availability_with_entry(
            &function,
            guaranteed_policies,
            Some(CpuFeatureSet::X86_64(X86FeatureSet::from_feature(
                X86TargetFeature::Fma3,
            ))),
        );
        assert!(with_entry_fma.is_available_at_block(block_id(0), avx2));
        assert!(with_entry_fma.is_available_at_block(block_id(0), fma3));
    }

    #[test]
    fn dispatch_requires_every_path_into_a_recursive_component() {
        let avx = X86TargetFeature::Avx;
        let guarded = X86FeatureSet::from_feature(avx);
        let empty = X86FeatureSet::EMPTY;
        // Root calls the first member twice. Both sites must prove AVX.
        let mut graph = DispatchGraph {
            offsets: vec![0, 2, 3, 4],
            calls: vec![(1, guarded), (1, guarded), (2, empty), (1, empty)],
            entry_vector: vec![false; 3],
            externally_entered: vec![true, false, false],
        };
        assert_eq!(graph.prove(avx), [false, true, true]);
        assert_eq!(graph.prove(X86TargetFeature::Avx2), [false; 3]);
        graph.calls[1].1 = empty;
        assert_eq!(graph.prove(avx), [false; 3]);
        graph.calls[1].1 = guarded;
        graph.externally_entered[2] = true;
        assert_eq!(graph.prove(avx), [false; 3]);
    }

    #[test]
    fn entry_avx_proven_handles_deployment_entry_vec256_and_guarded_callers() {
        let vec256_class = RegisterClassId(9);
        let make_vreg = |raw: u32, class: RegisterClassId| VirtualRegister {
            id: VirtualRegisterId(raw),
            scalar_type: u64_scalar(),
            class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(raw),
                source_value: ValueId::new(u64::from(raw) + 1).unwrap(),
            },
            entry_fixed_view: None,
            definition_site: None,
        };
        let make_func = |machine_raw: u64,
                         vregs: Vec<VirtualRegister>,
                         blocks: Vec<SelectedBlock>| SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(machine_raw).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block: block_id(0),
            blocks: SelectedBlocks::from(blocks),
        };

        // Function 1: entry block unconditionally uses a vec256 vreg -> proven even without contracts.
        let mut vec256_op = operand(0, 0, RegisterOperandAccess::Def);
        vec256_op.class = vec256_class;
        let entry_vec256_fn = make_func(
            1,
            vec![make_vreg(0, vec256_class)],
            vec![SelectedBlock {
                id: block_id(0),
                origin: selected_instructions::SelectedBlockOrigin::Source(source_block(1)),
                instructions: vec![instruction(
                    0,
                    SelectedInstructionKind::CopyI64,
                    vec![vec256_op],
                )],
                terminator: return_terminator(1),
            }],
        );
        // Function 2: calls before any vec256 op in entry block -> NOT proven by Rule 2.
        let call_before_vec256_fn = make_func(
            2,
            vec![make_vreg(0, vec256_class)],
            vec![SelectedBlock {
                id: block_id(0),
                origin: selected_instructions::SelectedBlockOrigin::Source(source_block(1)),
                instructions: vec![
                    instruction(
                        0,
                        SelectedInstructionKind::CallUnit {
                            target: selected_instructions::SelectedCallTarget::Machine(
                                MachineId::new(1).unwrap(),
                            ),
                        },
                        Vec::new(),
                    ),
                    instruction(1, SelectedInstructionKind::CopyI64, vec![vec256_op]),
                ],
                terminator: return_terminator(2),
            }],
        );

        let proven = compute_x86_entry_avx_proven(
            &[entry_vec256_fn.clone(), call_before_vec256_fn.clone()],
            None,
            Some(vec256_class),
        );
        assert_eq!(proven, vec![true, false]);

        // Frame evidence must not authorize AVX2 dispatch, even for an
        // unsorted input whose original graphs have gone out of scope.
        let analysis = X86DispatchAnalysis::new(None, Some(vec256_class));
        let summaries = [
            analysis.summarize(&call_before_vec256_fn),
            analysis.summarize(&entry_vec256_fn),
        ];
        assert_eq!(
            DispatchGraph::new(&summaries, None).prove(X86TargetFeature::Avx),
            [false, true]
        );
        assert_eq!(
            DispatchGraph::new(&summaries, None).prove(X86TargetFeature::Avx2),
            [false, false]
        );

        // With deployment Avx, every function is proven.
        let avx_contracts = SelectedProgramContracts::default()
            .with_x86_deployment_features(X86FeatureSet::from_feature(X86TargetFeature::Avx));
        let proven_deploy = compute_x86_entry_avx_proven(
            &[entry_vec256_fn, call_before_vec256_fn],
            Some(&avx_contracts),
            Some(vec256_class),
        );
        assert_eq!(proven_deploy, vec![true, true]);
    }
}
