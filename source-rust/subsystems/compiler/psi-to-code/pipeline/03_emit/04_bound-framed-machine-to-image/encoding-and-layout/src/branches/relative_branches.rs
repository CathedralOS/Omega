// We verify every placed relative branch in a framed function against its
// admitted instruction template and decode its target directly from the final bytes.
use machine_code::{
    FunctionFragmentBranchEvidence, FunctionFragmentConditionalBranchPredicate,
    FunctionFragmentEmissionPlan, FunctionFragmentInstructionSpan,
};
use selected_instructions::{MachineAlternativeFamily, SelectedBlockId, SelectedInstructionId};
use semantic_vocabulary::MachineId;
use target::Architecture;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct FunctionFrameBranchOrigins {
    pub(super) machine: MachineId,
    pub(super) controls: crate::pgo_layout::ResolvedControls<'static>, // Admitted branch templates and guard-elision decisions for this function.
    pub(super) branches: Vec<FrameBranchOrigin>, // Ordered 1:1 with the function's retained branch rows.
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct FrameBranchOrigin {
    pub(super) instruction: SelectedInstructionId,
    pub(super) branch: FunctionFragmentBranchEvidence,
    pub(super) elided: bool, // True when the branch emitted zero bytes (x86-64 fallthrough jump or AArch64 fallthrough guard).
}

use published_object::placed_body::issuer::PLACER;
pub use published_object::placed_body::{
    CheckedBranchSpan, CheckedFunctionBranches, InstalledFunctionBranches, RelativeBranchError,
};

enum UniqueMatch<T> {
    One(T),
    Missing,
    Duplicate,
}

enum UniqueMachineLookup<'a, T> {
    DirectStrictlySorted(&'a [T]),
    SortedIndex {
        items: &'a [T],
        entries: Vec<(MachineId, usize)>,
    },
}

impl<'a, T> UniqueMachineLookup<'a, T> {
    fn build(items: &'a [T], key: impl Fn(&T) -> MachineId) -> Self {
        if items.windows(2).all(|pair| key(&pair[0]) < key(&pair[1])) {
            return Self::DirectStrictlySorted(items);
        }
        let mut entries: Vec<(MachineId, usize)> = items
            .iter()
            .enumerate()
            .map(|(index, item)| (key(item), index))
            .collect();
        entries.sort_unstable_by_key(|&(machine, index)| (machine, index));
        Self::SortedIndex { items, entries }
    }

    fn find_unique(
        &self,
        hint_index: usize,
        machine: MachineId,
        key: impl Fn(&T) -> MachineId,
    ) -> UniqueMatch<&'a T> {
        match self {
            Self::DirectStrictlySorted(items) => {
                if let Some(row) = items.get(hint_index)
                    && key(row) == machine
                {
                    return UniqueMatch::One(row);
                }
                match items.binary_search_by_key(&machine, &key) {
                    Ok(pos) => UniqueMatch::One(&items[pos]),
                    Err(_) => UniqueMatch::Missing,
                }
            }
            Self::SortedIndex { items, entries } => {
                let start = entries.partition_point(|&(candidate, _)| candidate < machine);
                let Some(&(found_machine, item_index)) = entries.get(start) else {
                    return UniqueMatch::Missing;
                };
                if found_machine != machine {
                    return UniqueMatch::Missing;
                }
                if entries
                    .get(start + 1)
                    .is_some_and(|&(next_machine, _)| next_machine == machine)
                {
                    return UniqueMatch::Duplicate;
                }
                UniqueMatch::One(&items[item_index])
            }
        }
    }
}

/// Validate every placed function's relative branches in O(F) when fragments and
/// branch origins are strictly sorted and aligned (O(F log F) worst case), avoiding
/// repeated O(F) linear scans per function.
pub(super) fn validate_all_published_relative_branches(
    fragments: &FunctionFragmentEmissionPlan,
    origins: &[FunctionFrameBranchOrigins],
) -> std::sync::Arc<[InstalledFunctionBranches]> {
    let fragment_lookup =
        UniqueMachineLookup::build(&fragments.functions, |function| function.machine);
    let origin_lookup = UniqueMachineLookup::build(origins, |origin| origin.machine);
    let mut functions: Vec<InstalledFunctionBranches> = fragments
        .functions
        .iter()
        .enumerate()
        .map(|(index, function)| {
            let checked = match (
                fragment_lookup.find_unique(index, function.machine, |function| function.machine),
                origin_lookup.find_unique(index, function.machine, |origin| origin.machine),
            ) {
                (UniqueMatch::Duplicate, _) | (_, UniqueMatch::Duplicate) => {
                    Err(RelativeBranchError::SourceShapeMismatch(function.machine))
                }
                (UniqueMatch::Missing, _) | (_, UniqueMatch::Missing) => {
                    Err(RelativeBranchError::MissingFunction(function.machine))
                }
                (UniqueMatch::One(current), UniqueMatch::One(source_function)) => {
                    validate_resolved_function_branches(
                        fragments.target.architecture,
                        current,
                        source_function,
                        &function.bytes,
                    )
                }
            };
            InstalledFunctionBranches {
                machine: function.machine,
                checked,
            }
        })
        .collect();
    if functions.len() > 1 && !functions.is_sorted_by_key(|row| row.machine) {
        functions.sort_unstable_by_key(|row| row.machine);
    }
    std::sync::Arc::from(functions)
}

/// Read each placed branch using the instruction form and target block that belong to it.
#[cfg(test)]
pub(super) fn validate_published_relative_branches(
    fragments: &FunctionFragmentEmissionPlan,
    origins: &[FunctionFrameBranchOrigins],
    machine: MachineId,
    bytes: &[u8],
) -> Result<CheckedFunctionBranches, RelativeBranchError> {
    let mut source = origins
        .iter()
        .filter(|function| function.machine == machine);
    let source_function = source
        .next()
        .ok_or(RelativeBranchError::MissingFunction(machine))?;
    if source.next().is_some() {
        return Err(RelativeBranchError::SourceShapeMismatch(machine));
    }
    let mut functions = fragments
        .functions
        .iter()
        .filter(|function| function.machine == machine);
    let current = functions
        .next()
        .ok_or(RelativeBranchError::MissingFunction(machine))?;
    if functions.next().is_some() {
        return Err(RelativeBranchError::SourceShapeMismatch(machine));
    }
    validate_resolved_function_branches(
        fragments.target.architecture,
        current,
        source_function,
        bytes,
    )
}

fn validate_resolved_function_branches(
    architecture: Architecture,
    current: &machine_code::FunctionFragment,
    source_function: &FunctionFrameBranchOrigins,
    bytes: &[u8],
) -> Result<CheckedFunctionBranches, RelativeBranchError> {
    if u64::try_from(bytes.len()) != Ok(current.byte_count) {
        return Err(RelativeBranchError::ArtifactMismatch);
    }
    let mut rows = Vec::new();
    let mut checked_bytes = Vec::new();
    validate_rows(
        architecture,
        current,
        source_function,
        current.instructions().filter(|row| row.branch.is_some()),
        |row| {
            let start = usize::try_from(row.offset).ok()?;
            bytes.get(start..start.checked_add(row.bytes.len())?)
        },
        |row, decoded| {
            let offset =
                usize::try_from(row.offset).map_err(|_| RelativeBranchError::OffsetOverflow)?;
            let start = checked_bytes.len();
            checked_bytes.extend_from_slice(decoded);
            rows.push(CheckedBranchSpan {
                instruction: row.instruction,
                offset,
                checked_bytes: start..checked_bytes.len(),
            });
            Ok(())
        },
    )?;
    // Branches target the framed body. The installed symbol also covers the
    // alignment bytes that text placement appends after the last instruction.
    let padding_start = checked_bytes.len();
    let placed_length =
        crate::text_placement::padded_function_byte_count(architecture, current.byte_count)
            .map_err(|_| RelativeBranchError::ArtifactMismatch)?;
    let padding = usize::try_from(placed_length - current.byte_count)
        .map_err(|_| RelativeBranchError::OffsetOverflow)?;
    if padding != 0 {
        crate::text_placement::append_x86_64_nop_padding(&mut checked_bytes, padding);
    }
    Ok(CheckedFunctionBranches::from_placement(
        PLACER,
        bytes.len(),
        rows,
        checked_bytes,
        padding_start,
    ))
}

fn validate_rows<'a, 'bytes>(
    architecture: Architecture,
    current: &'a machine_code::FunctionFragment,
    source_function: &FunctionFrameBranchOrigins,
    candidates: impl IntoIterator<Item = &'a FunctionFragmentInstructionSpan>,
    bytes_for: impl Fn(&'a FunctionFragmentInstructionSpan) -> Option<&'bytes [u8]>,
    mut record: impl FnMut(&FunctionFragmentInstructionSpan, &[u8]) -> Result<(), RelativeBranchError>,
) -> Result<(), RelativeBranchError> {
    use RelativeBranchError as Error;
    let machine = current.machine;
    let blocks_strictly_sorted = current
        .blocks
        .windows(2)
        .all(|pair| pair[0].block < pair[1].block);
    let sorted_offsets = if blocks_strictly_sorted {
        None
    } else {
        let mut offsets: Vec<_> = current
            .blocks
            .iter()
            .map(|block| (block.block, block.offset))
            .collect();
        offsets.sort_unstable_by_key(|row| row.0);
        if offsets.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(Error::SourceShapeMismatch(machine));
        }
        Some(offsets)
    };
    let branches_strictly_sorted = source_function
        .branches
        .windows(2)
        .all(|pair| pair[0].instruction < pair[1].instruction);
    if !branches_strictly_sorted {
        let mut identities: Vec<_> = source_function
            .branches
            .iter()
            .map(|row| row.instruction)
            .collect();
        identities.sort_unstable();
        if identities.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(Error::SourceShapeMismatch(machine));
        }
    }
    let lookup_block_offset = |block: SelectedBlockId| -> Option<u64> {
        if let Some(offsets) = sorted_offsets.as_deref() {
            if let Some(&(id, offset)) = offsets.get(block.0 as usize)
                && id == block
            {
                return Some(offset);
            }
            offsets
                .binary_search_by_key(&block, |row| row.0)
                .ok()
                .map(|index| offsets[index].1)
        } else {
            if let Some(entry) = current.blocks.get(block.0 as usize)
                && entry.block == block
            {
                return Some(entry.offset);
            }
            current
                .blocks
                .binary_search_by_key(&block, |entry| entry.block)
                .ok()
                .map(|index| current.blocks[index].offset)
        }
    };
    let mut source_rows = source_function.branches.iter();
    let mut candidates = candidates.into_iter();
    for retained in current.instructions().filter(|row| row.branch.is_some()) {
        let candidate = candidates
            .next()
            .ok_or(Error::SourceShapeMismatch(machine))?;
        if candidate.instruction != retained.instruction
            || candidate.alternative != retained.alternative
            || candidate.offset != retained.offset
            || candidate.bytes.len() != retained.bytes.len()
            || candidate.provenance != retained.provenance
            || candidate.control != retained.control
            || candidate.internal_machine_fixup != retained.internal_machine_fixup
            || candidate.normalized_foreign_call_fixup != retained.normalized_foreign_call_fixup
            || candidate.image_address_fixup != retained.image_address_fixup
        {
            return Err(Error::ArtifactMismatch);
        }
        let source_row = source_rows
            .next()
            .ok_or(Error::SourceShapeMismatch(machine))?;
        if source_row.instruction != retained.instruction {
            return Err(Error::SourceShapeMismatch(machine));
        }
        let branch = candidate.branch.as_deref().ok_or(Error::ArtifactMismatch)?;
        let inside = |offset| offset < current.byte_count;
        let targets_inside = match branch {
            FunctionFragmentBranchEvidence::Jump(row) => inside(row.target_offset),
            FunctionFragmentBranchEvidence::Conditional(row) => {
                inside(row.when_taken_offset) && inside(row.when_fallthrough_offset)
            }
        };
        if !targets_inside {
            return Err(Error::ArtifactMismatch);
        }
        let bytes = bytes_for(candidate).ok_or(Error::ArtifactMismatch)?;
        validate_branch_row(
            &source_row.branch,
            source_row.elided,
            candidate,
            bytes,
            architecture,
            &source_function.controls,
            lookup_block_offset,
        )?;
        record(candidate, bytes)?;
    }
    if candidates.next().is_some() || source_rows.next().is_some() {
        return Err(Error::SourceShapeMismatch(machine));
    }
    Ok(())
}

const fn conditional_branch_family(
    predicate: FunctionFragmentConditionalBranchPredicate,
) -> MachineAlternativeFamily {
    match predicate {
        FunctionFragmentConditionalBranchPredicate::NonZeroV1 => {
            MachineAlternativeFamily::ConditionalBranchNonZero
        }
        FunctionFragmentConditionalBranchPredicate::ZeroV1 => {
            MachineAlternativeFamily::ConditionalBranchZero
        }
        FunctionFragmentConditionalBranchPredicate::BranchIfNonZeroI64V1 => {
            MachineAlternativeFamily::BranchIfNonZeroI64
        }
        FunctionFragmentConditionalBranchPredicate::BranchIfZeroI64V1 => {
            MachineAlternativeFamily::BranchIfZeroI64
        }
        FunctionFragmentConditionalBranchPredicate::U64LessThanV1 => {
            MachineAlternativeFamily::ConditionalBranchU64LessThan
        }
        FunctionFragmentConditionalBranchPredicate::I64LessThanV1 => {
            MachineAlternativeFamily::ConditionalBranchI64LessThan
        }
        FunctionFragmentConditionalBranchPredicate::U64GreaterOrEqualV1 => {
            MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual
        }
        FunctionFragmentConditionalBranchPredicate::I64GreaterOrEqualV1 => {
            MachineAlternativeFamily::ConditionalBranchI64GreaterOrEqual
        }
        FunctionFragmentConditionalBranchPredicate::U64LessOrEqualV1 => {
            MachineAlternativeFamily::ConditionalBranchU64LessOrEqual
        }
        FunctionFragmentConditionalBranchPredicate::U64GreaterThanV1 => {
            MachineAlternativeFamily::ConditionalBranchU64GreaterThan
        }
    }
}

pub(super) fn validate_branch_row(
    source_branch: &FunctionFragmentBranchEvidence,
    source_elided: bool,
    candidate: &FunctionFragmentInstructionSpan,
    bytes: &[u8],
    architecture: Architecture,
    controls: &crate::pgo_layout::ResolvedControls<'_>,
    block_offset: impl Fn(SelectedBlockId) -> Option<u64>,
) -> Result<(), RelativeBranchError> {
    use FunctionFragmentBranchEvidence as Branch;
    let Some(branch) = candidate.branch.as_deref() else {
        return Err(RelativeBranchError::ArtifactMismatch);
    };
    if bytes.is_empty() != source_elided {
        return Err(RelativeBranchError::BranchBytes(candidate.instruction));
    }
    let guard_elided = architecture == Architecture::Aarch64
        && controls.is_fallthrough_guard(candidate.instruction);
    if guard_elided && (!source_elided || !matches!(branch, Branch::Conditional(_))) {
        return Err(RelativeBranchError::ArtifactMismatch);
    }
    if source_elided && !guard_elided {
        let (Branch::Jump(source), Branch::Jump(placed)) = (source_branch, branch) else {
            return Err(RelativeBranchError::BranchBytes(candidate.instruction));
        };
        let form = controls
            .get(candidate.instruction)
            .map(|forms| &forms.baseline)
            .ok_or(RelativeBranchError::BranchBytes(candidate.instruction))?;
        let target = block_offset(placed.target_block)
            .ok_or(RelativeBranchError::MissingTargetBlock(placed.target_block))?;
        // :X86AlignedFallthrough
        // On x86-64, loop or block alignment may insert up to 15 bytes of NOP
        // padding before a 16-byte-aligned fallthrough block, so the target can
        // sit up to 15 bytes past the branch end if aligned to 16.
        let valid_fallthrough = target == candidate.offset
            || (architecture == Architecture::X86_64
                && target > candidate.offset
                && target - candidate.offset < 16
                && target.is_multiple_of(16));
        return if candidate.alternative == form.alternative
            && candidate.alternative.family == MachineAlternativeFamily::Jump
            && source.source_block == placed.source_block
            && source.target_edge == placed.target_edge
            && source.target_block == placed.target_block
            && source.decoded_effects == placed.decoded_effects
            && form.footprint.encoded == *placed.decoded_effects
            && valid_fallthrough
            && placed.target_offset == target
            && placed.byte_displacement == 0
        {
            Ok(())
        } else {
            Err(RelativeBranchError::BranchFallthroughMismatch(
                candidate.instruction,
            ))
        };
    }
    let forms = controls
        .get(candidate.instruction)
        .ok_or(RelativeBranchError::BranchBytes(candidate.instruction))?;
    // An elided guard has no branch word to decode. Check the original
    // alternative, both edge identities, both coordinates and physical
    // fallthrough against the independently replayed decision.
    let (form, decoded_target) = if guard_elided {
        if candidate.alternative != forms.baseline.alternative {
            return Err(RelativeBranchError::BranchBytes(candidate.instruction));
        }
        (&forms.baseline, None)
    } else {
        let form = forms
            .matching(candidate.alternative, bytes.len())
            .ok_or(RelativeBranchError::BranchBytes(candidate.instruction))?;
        let target = form
            .read_target(bytes, candidate.offset, architecture)
            .ok_or(RelativeBranchError::BranchBytes(candidate.instruction))?;
        (form, Some(target))
    };
    if let (Branch::Jump(source_branch), Branch::Jump(branch)) = (source_branch, branch) {
        if source_branch.source_block != branch.source_block
            || source_branch.target_edge != branch.target_edge
            || source_branch.target_block != branch.target_block
            || source_branch.decoded_effects != branch.decoded_effects
        {
            return Err(RelativeBranchError::ArtifactMismatch);
        }
        let target = block_offset(branch.target_block)
            .ok_or(RelativeBranchError::MissingTargetBlock(branch.target_block))?;
        // x86-64 measures relative displacements from the next instruction's RIP;
        // AArch64 measures PC-relative branch offsets from the branch instruction itself.
        let reference = match architecture {
            Architecture::X86_64 => candidate
                .offset
                .checked_add(bytes.len() as u64)
                .ok_or(RelativeBranchError::OffsetOverflow)?,
            Architecture::Aarch64 => candidate.offset,
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => {
                return Err(RelativeBranchError::ArtifactMismatch);
            }
        };
        let displacement = i64::try_from(i128::from(target) - i128::from(reference))
            .map_err(|_| RelativeBranchError::OffsetOverflow)?;
        if branch.target_offset != target || branch.byte_displacement != displacement {
            return Err(RelativeBranchError::ArtifactMismatch);
        }
        if decoded_target != Some(target)
            || form.alternative.family != MachineAlternativeFamily::Jump
        {
            return Err(RelativeBranchError::BranchBytes(candidate.instruction));
        }
        return if form.footprint.encoded == *branch.decoded_effects {
            Ok(())
        } else {
            Err(RelativeBranchError::BranchEffectsMismatch(
                candidate.instruction,
            ))
        };
    }
    let (Branch::Conditional(source_branch), Branch::Conditional(branch)) = (source_branch, branch)
    else {
        return Err(RelativeBranchError::ArtifactMismatch);
    };
    if source_branch.predicate != branch.predicate
        || source_branch.source_block != branch.source_block
        || source_branch.when_taken_edge != branch.when_taken_edge
        || source_branch.when_taken_block != branch.when_taken_block
        || source_branch.when_fallthrough_edge != branch.when_fallthrough_edge
        || source_branch.when_fallthrough_block != branch.when_fallthrough_block
        || source_branch.decoded_register_reads != branch.decoded_register_reads
        || source_branch.decoded_effects != branch.decoded_effects
    {
        return Err(RelativeBranchError::ArtifactMismatch);
    }
    let taken = block_offset(branch.when_taken_block).ok_or(
        RelativeBranchError::MissingTargetBlock(branch.when_taken_block),
    )?;
    let fallthrough = block_offset(branch.when_fallthrough_block).ok_or(
        RelativeBranchError::MissingTargetBlock(branch.when_fallthrough_block),
    )?;
    let end = candidate
        .offset
        .checked_add(u64::try_from(bytes.len()).map_err(|_| RelativeBranchError::OffsetOverflow)?)
        .ok_or(RelativeBranchError::OffsetOverflow)?;
    // :X86AlignedFallthrough
    let valid_fallthrough = fallthrough == end
        || (architecture == Architecture::X86_64
            && fallthrough > end
            && fallthrough - end < 16
            && fallthrough.is_multiple_of(16));
    if !valid_fallthrough {
        return Err(RelativeBranchError::BranchFallthroughMismatch(
            candidate.instruction,
        ));
    }
    let reference = match architecture {
        Architecture::X86_64 => end,
        Architecture::Aarch64 => candidate.offset,
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(RelativeBranchError::ArtifactMismatch);
        }
    };
    let displacement = i64::try_from(i128::from(taken) - i128::from(reference))
        .map_err(|_| RelativeBranchError::OffsetOverflow)?;
    if branch.when_taken_offset != taken
        || branch.when_fallthrough_offset != fallthrough
        || branch.byte_displacement != displacement
    {
        return Err(RelativeBranchError::ArtifactMismatch);
    }
    if (!guard_elided && decoded_target != Some(taken))
        || form.alternative.family != conditional_branch_family(branch.predicate)
    {
        return Err(RelativeBranchError::BranchBytes(candidate.instruction));
    }
    if form.footprint.register_reads.as_slice() != branch.decoded_register_reads.as_ref()
        || form.footprint.encoded != *branch.decoded_effects
    {
        return Err(RelativeBranchError::BranchEffectsMismatch(
            candidate.instruction,
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unique_machine_lookup_handles_strictly_sorted_unsorted_missing_and_duplicate() {
        let mk = |n: u64| MachineId::new(n).unwrap();

        // 1. Strictly sorted uses zero-alloc DirectStrictlySorted with O(1) hint and O(log F) fallback.
        let sorted = vec![(mk(2), 20), (mk(5), 50), (mk(9), 90), (mk(14), 140)];
        let sorted_lookup = UniqueMachineLookup::build(&sorted, |row| row.0);
        assert!(matches!(
            sorted_lookup,
            UniqueMachineLookup::DirectStrictlySorted(_)
        ));
        assert!(matches!(
            sorted_lookup.find_unique(1, mk(5), |row| row.0),
            UniqueMatch::One(&(_, 50))
        ));
        assert!(matches!(
            sorted_lookup.find_unique(0, mk(14), |row| row.0),
            UniqueMatch::One(&(_, 140))
        ));
        assert!(matches!(
            sorted_lookup.find_unique(0, mk(7), |row| row.0),
            UniqueMatch::Missing
        ));

        // 2. Unsorted with a duplicate uses SortedIndex, returning One/Missing/Duplicate per machine.
        let unsorted = vec![(mk(9), 90), (mk(2), 20), (mk(5), 50), (mk(2), 21)];
        let unsorted_lookup = UniqueMachineLookup::build(&unsorted, |row| row.0);
        assert!(matches!(
            unsorted_lookup,
            UniqueMachineLookup::SortedIndex { .. }
        ));
        assert!(matches!(
            unsorted_lookup.find_unique(0, mk(9), |row| row.0),
            UniqueMatch::One(&(_, 90))
        ));
        assert!(matches!(
            unsorted_lookup.find_unique(0, mk(5), |row| row.0),
            UniqueMatch::One(&(_, 50))
        ));
        assert!(matches!(
            unsorted_lookup.find_unique(0, mk(2), |row| row.0),
            UniqueMatch::Duplicate
        ));
        assert!(matches!(
            unsorted_lookup.find_unique(0, mk(7), |row| row.0),
            UniqueMatch::Missing
        ));
    }
}
