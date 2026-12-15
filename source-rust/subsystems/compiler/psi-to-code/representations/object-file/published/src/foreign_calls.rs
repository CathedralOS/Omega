//! Resolve the foreign-call physical plan against current placed instruction
//! spans. No selected function or earlier executable program is read here.

use machine_code::foreign_call_plans::{
    ForeignCallPlanError, InstructionSpanObligation, InstructionSpanSequence,
    PhysicalForeignCallPlan,
};
use semantic_vocabulary::MachineId;
use target_vocabulary::CallSiteOwner;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectForeignCall {
    pub machine: MachineId,
    pub owner: CallSiteOwner,
    pub operation_ordinal: usize,
    pub binding: target_vocabulary::NormalizedForeignCallBinding,
    pub provider_execution: machine_code::ExternalExecutionRecord,
    pub caller_live_bytes: u32,
    pub scalar_arguments: Vec<machine_code::ForeignCallScalarArgumentRecord>,
    pub callback_addresses: Vec<machine_code::CallbackAddressMaterialization>,
    pub scalar_result: Option<machine_code::ForeignCallScalarResultRecord>,
    pub x86_floating_control: Option<machine_code::ForeignCallFloatingControlRecord>,
    pub aarch64_floating_control: Option<machine_code::ForeignCallFloatingControlRecord>,
    pub text_offset: usize,
    /// Text-section offset of the byte after the call instruction: the
    /// return address a host stack trace shows for a frame inside the callee.
    pub return_text_offset: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ForeignCallPlacementError {
    ForeignCallProgramMismatch,
    InvalidForeignCallSite {
        caller: MachineId,
        owner: CallSiteOwner,
        offset: usize,
    },
    Plan(ForeignCallPlanError),
}

impl From<ForeignCallPlanError> for ForeignCallPlacementError {
    fn from(error: ForeignCallPlanError) -> Self {
        Self::Plan(error)
    }
}
diagnostics::debug_display!(ForeignCallPlacementError);
impl std::error::Error for ForeignCallPlacementError {}

pub fn derive_normalized_foreign_call_custody(
    plans: &machine_code::foreign_call_plans::PhysicalForeignCallPlans,
    section: &machine_code::RelocationFreeTextSectionPlacement,
) -> Result<Vec<ObjectForeignCall>, ForeignCallPlacementError> {
    if plans.psi != section.psi || plans.target != section.target {
        return Err(ForeignCallPlacementError::ForeignCallProgramMismatch);
    }
    let mut placed = Vec::with_capacity(plans.calls.len());
    let mut cached_fragment: Option<(MachineId, usize, Option<FragmentSpanIndex>)> = None;
    for plan in &plans.calls {
        placed.push(place_foreign_call_with_cache(
            plan,
            section,
            &mut cached_fragment,
        )?);
    }
    Ok(placed)
}

pub fn fragment_instruction_span(
    fragment: &machine_code::PlacedFunctionFragment,
    instruction: selected_instructions::SelectedInstructionId,
) -> Option<(u64, u64)> {
    let mut spans = fragment
        .instructions()
        .filter(|span| span.instruction == instruction);
    let span = spans.next()?;
    span.section_offset.checked_add(span.byte_count)?;
    spans
        .next()
        .is_none()
        .then_some((span.section_offset, span.byte_count))
}

/// Check each exact instruction, including empty encodings, before joining the
/// first start and final end. A gap, overlap, missing span or overflow refuses.
pub fn resolve_instruction_sequence(
    fragment: &machine_code::PlacedFunctionFragment,
    sequence: &InstructionSpanSequence,
) -> Option<(u64, u64)> {
    let (&first, rest) = sequence.0.split_first()?;
    let (start, count) = fragment_instruction_span(fragment, first)?;
    let mut end = start.checked_add(count)?;
    for &instruction in rest {
        let (next, count) = fragment_instruction_span(fragment, instruction)?;
        if next != end {
            return None;
        }
        end = next.checked_add(count)?;
    }
    Some((start, end.checked_sub(start)?))
}

#[derive(Clone, Copy)]
enum IndexedSpan {
    Absent,
    Valid(u64, u64),
    Invalid,
}

enum FragmentSpanIndex {
    Dense(Vec<IndexedSpan>),
    Sorted(Vec<(u32, IndexedSpan)>),
}

impl FragmentSpanIndex {
    fn build(fragment: &machine_code::PlacedFunctionFragment) -> Self {
        let mut count = 0usize;
        let mut max_id = 0u32;
        for span in fragment.instructions() {
            count += 1;
            max_id = max_id.max(span.instruction.0);
        }
        let dense_len = (max_id as usize).saturating_add(1);
        if dense_len <= 4096 && dense_len <= count.saturating_mul(4).max(64) {
            let mut table = vec![IndexedSpan::Absent; dense_len];
            for span in fragment.instructions() {
                let slot = &mut table[span.instruction.0 as usize];
                *slot = match *slot {
                    IndexedSpan::Absent => {
                        if span.section_offset.checked_add(span.byte_count).is_some() {
                            IndexedSpan::Valid(span.section_offset, span.byte_count)
                        } else {
                            IndexedSpan::Invalid
                        }
                    }
                    IndexedSpan::Valid(_, _) | IndexedSpan::Invalid => IndexedSpan::Invalid,
                };
            }
            Self::Dense(table)
        } else {
            let mut entries: Vec<(u32, IndexedSpan)> = Vec::with_capacity(count);
            let mut strictly_increasing = true;
            for span in fragment.instructions() {
                let id = span.instruction.0;
                if let Some(&(prev_id, _)) = entries.last()
                    && prev_id >= id
                {
                    strictly_increasing = false;
                }
                let entry = if span.section_offset.checked_add(span.byte_count).is_some() {
                    IndexedSpan::Valid(span.section_offset, span.byte_count)
                } else {
                    IndexedSpan::Invalid
                };
                entries.push((id, entry));
            }
            if !strictly_increasing {
                if entries.len() > 1 && !entries.is_sorted_by_key(|(id, _)| *id) {
                    entries.sort_unstable_by_key(|(id, _)| *id);
                }
                let mut write = 0usize;
                let mut read = 0usize;
                while read < entries.len() {
                    let id = entries[read].0;
                    let mut merged = entries[read].1;
                    read += 1;
                    while read < entries.len() && entries[read].0 == id {
                        merged = IndexedSpan::Invalid;
                        read += 1;
                    }
                    entries[write] = (id, merged);
                    write += 1;
                }
                entries.truncate(write);
            }
            Self::Sorted(entries)
        }
    }

    fn get(&self, instruction: selected_instructions::SelectedInstructionId) -> Option<(u64, u64)> {
        let entry = match self {
            Self::Dense(table) => table.get(instruction.0 as usize).copied(),
            Self::Sorted(entries) => entries
                .binary_search_by_key(&instruction.0, |(id, _)| *id)
                .ok()
                .map(|index| entries[index].1),
        };
        match entry {
            Some(IndexedSpan::Valid(offset, count)) => Some((offset, count)),
            _ => None,
        }
    }

    fn resolve_sequence(&self, sequence: &InstructionSpanSequence) -> Option<(u64, u64)> {
        let (&first, rest) = sequence.0.split_first()?;
        let (start, count) = self.get(first)?;
        let mut end = start.checked_add(count)?;
        for &instruction in rest {
            let (next, count) = self.get(instruction)?;
            if next != end {
                return None;
            }
            end = next.checked_add(count)?;
        }
        Some((start, end.checked_sub(start)?))
    }
}

pub fn place_foreign_call(
    plan: &PhysicalForeignCallPlan,
    section: &machine_code::RelocationFreeTextSectionPlacement,
) -> Result<ObjectForeignCall, ForeignCallPlacementError> {
    let mut cached_fragment = None;
    place_foreign_call_with_cache(plan, section, &mut cached_fragment)
}

fn place_foreign_call_with_cache(
    plan: &PhysicalForeignCallPlan,
    section: &machine_code::RelocationFreeTextSectionPlacement,
    cached_fragment: &mut Option<(MachineId, usize, Option<FragmentSpanIndex>)>,
) -> Result<ObjectForeignCall, ForeignCallPlacementError> {
    let record = &plan.record;
    let owner = CallSiteOwner::from(record.invocation_site);
    let invalid = |reason| {
        ForeignCallPlacementError::from(ForeignCallPlanError::InvalidForeignCallProjection {
            caller: plan.machine,
            owner,
            reason,
        })
    };
    if record.call.binding.native_target() != Some(section.target)
        || !record.call.binding.has_valid_entry_mechanism()
    {
        return Err(invalid(
            "binding target or native entry mechanism does not match",
        ));
    }
    let cache_hit = matches!(
        cached_fragment,
        Some((machine, _, _)) if *machine == plan.machine
    );
    if !cache_hit {
        let mut functions = section
            .functions
            .iter()
            .enumerate()
            .filter(|(_, function)| function.machine == plan.machine);
        let (Some((fragment_index, _)), None) = (functions.next(), functions.next()) else {
            return Err(invalid("foreign call has no unique placed caller"));
        };
        *cached_fragment = Some((plan.machine, fragment_index, None));
    }
    let (_, fragment_index, cached_span_index) = cached_fragment
        .as_mut()
        .expect("caller fragment cached above");
    let fragment = &section.functions[*fragment_index];
    let mut spans = fragment
        .blocks
        .iter()
        .filter(|block| block.block == plan.block)
        .flat_map(|block| &block.instructions)
        .filter(|span| span.instruction == record.instruction);
    let (Some(call_span), None) = (spans.next(), spans.next()) else {
        return Err(invalid(
            "native call has no unique emitted instruction span",
        ));
    };
    let needs_span_index = !plan.spans.is_empty()
        || !plan.arguments.is_empty()
        || plan.result.is_some()
        || plan.floating_control.is_some();
    let span_index: Option<&FragmentSpanIndex> = if needs_span_index {
        Some(cached_span_index.get_or_insert_with(|| FragmentSpanIndex::build(fragment)))
    } else {
        None
    };
    for obligation in &plan.spans {
        let index = span_index.expect("built for non-empty spans");
        let valid = match obligation {
            InstructionSpanObligation::NonEmpty(instruction) => {
                index.get(*instruction).is_some_and(|(_, count)| count != 0)
            }
            InstructionSpanObligation::Before { first, second } => index
                .get(*first)
                .zip(index.get(*second))
                .is_some_and(|((start, count), (next, _))| {
                    start.checked_add(count).is_some_and(|end| end <= next)
                }),
            InstructionSpanObligation::Contiguous(sequence) => {
                index.resolve_sequence(sequence).is_some()
            }
        };
        if !valid {
            return Err(invalid(
                "foreign transport spans violate their physical plan",
            ));
        }
    }
    let mut fields = section
        .unresolved_normalized_foreign_calls
        .iter()
        .filter(|field| {
            field.caller == plan.machine && field.invocation_site == record.invocation_site
        });
    use machine_code::NormalizedForeignCallResolutionState as State;
    use target_vocabulary::NormalizedForeignCallMechanism as Mechanism;
    let expected_state = if matches!(record.call.binding.mechanism, Mechanism::FixedActivation(_)) {
        Some(State::UnresolvedFixedActivationFieldV1)
    } else {
        record
            .call
            .binding
            .import_locator()
            .map(|_| State::UnresolvedImportFieldV1)
    };
    let field = match (expected_state, fields.next(), fields.next()) {
        (Some(state), Some(field), None) => {
            if field.instruction != record.instruction
                || field.boundary != record.call.boundary
                || usize::try_from(field.ordinal) != Ok(plan.ordinal)
                || field.block != plan.block
                || field.call_section_offset != call_span.section_offset
                || field.call_function_offset != call_span.function_offset
                || field.call_byte_count != call_span.byte_count
                || field.state != state
            {
                return Err(invalid(
                    "placed import field does not match the physical call",
                ));
            }
            Some(field)
        }
        (None, None, None) => None,
        _ => {
            return Err(invalid(
                "import relocation count does not match the native binding",
            ));
        }
    };
    let text_offset =
        usize::try_from(field.map_or(call_span.section_offset, |field| field.field_section_offset))
            .map_err(|_| invalid("native instruction offset is not addressable"))?;
    let return_text_offset = call_span
        .section_offset
        .checked_add(call_span.byte_count)
        .and_then(|end| usize::try_from(end).ok())
        .ok_or_else(|| invalid("native call end is not addressable"))?;
    let scalar_arguments = plan
        .arguments
        .iter()
        .map(|argument| {
            let index = span_index.expect("built for non-empty arguments");
            let (offset, count) = index.resolve_sequence(&argument.span).ok_or_else(|| {
                invalid("scalar argument transport has no exact contiguous emitted span")
            })?;
            Ok(machine_code::ForeignCallScalarArgumentRecord {
                parameter_index: argument.parameter_index,
                source: argument.source,
                placement: argument.placement.clone(),
                code_offset: usize::try_from(offset)
                    .map_err(|_| ForeignCallPlanError::TextSizeOverflow)?,
                byte_count: usize::try_from(count)
                    .map_err(|_| ForeignCallPlanError::TextSizeOverflow)?,
            })
        })
        .collect::<Result<_, ForeignCallPlacementError>>()?;
    let scalar_result = plan
        .result
        .as_ref()
        .map(|result| {
            let index = span_index.expect("built for present result");
            let (offset, count) = index
                .get(result.instruction)
                .ok_or_else(|| invalid("scalar result normalization has no emitted span"))?;
            Ok::<_, ForeignCallPlacementError>(machine_code::ForeignCallScalarResultRecord {
                home: result.home,
                source: result.source.clone(),
                code_offset: usize::try_from(offset)
                    .map_err(|_| ForeignCallPlanError::TextSizeOverflow)?,
                byte_count: usize::try_from(count)
                    .map_err(|_| ForeignCallPlanError::TextSizeOverflow)?,
            })
        })
        .transpose()?;
    let control = plan
        .floating_control
        .map(|control| {
            let index = span_index.expect("built for present floating control");
            let (save, save_count) = index
                .get(control.save)
                .ok_or_else(|| invalid("foreign control save has no emitted span"))?;
            let (restore, restore_count) = index
                .get(control.restore)
                .ok_or_else(|| invalid("foreign control restore has no emitted span"))?;
            Ok::<_, ForeignCallPlacementError>(machine_code::ForeignCallFloatingControlRecord {
                target: section.target,
                saved_slot_byte_offset: control.saved_slot_byte_offset,
                save_offset: usize::try_from(save)
                    .map_err(|_| ForeignCallPlanError::TextSizeOverflow)?,
                save_byte_count: usize::try_from(save_count)
                    .map_err(|_| ForeignCallPlanError::TextSizeOverflow)?,
                restore_offset: usize::try_from(restore)
                    .map_err(|_| ForeignCallPlanError::TextSizeOverflow)?,
                restore_byte_count: usize::try_from(restore_count)
                    .map_err(|_| ForeignCallPlanError::TextSizeOverflow)?,
            })
        })
        .transpose()?;
    let (x86_floating_control, aarch64_floating_control) = match section.target.architecture {
        target::Architecture::X86_64 => (control, None),
        target::Architecture::Aarch64 => (None, control),
        target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => (None, None),
    };
    let callback_addresses = callback_address_custody(
        record,
        field.map_or(&[], |field| field.callback_materializations.as_slice()),
        plan.machine,
        owner,
    )?;
    Ok(ObjectForeignCall {
        machine: plan.machine,
        owner,
        operation_ordinal: plan.operation_ordinal,
        binding: record.call.binding.clone(),
        provider_execution: record.call.provider_execution.into(),
        caller_live_bytes: plan.caller_live_bytes,
        scalar_arguments,
        callback_addresses,
        scalar_result,
        x86_floating_control,
        aarch64_floating_control,
        text_offset,
        return_text_offset,
    })
}

fn callback_address_custody(
    record: &selected_instructions::SelectedNormalizedForeignCall,
    placed: &[machine_code::PlacedCallbackAddressMaterialization],
    caller: MachineId,
    owner: CallSiteOwner,
) -> Result<Vec<machine_code::CallbackAddressMaterialization>, ForeignCallPlacementError> {
    let invalid = || ForeignCallPlacementError::InvalidForeignCallSite {
        caller,
        owner,
        offset: 0,
    };
    let plan = &record.call.binding.boundary_entry_plan.call;
    if record.call.callbacks.len() != placed.len()
        || placed.len() != plan.callback_materializations.len()
    {
        return Err(invalid());
    }
    if placed.is_empty() {
        return Ok(Vec::new());
    }
    let mut custody = Vec::with_capacity(placed.len());
    for (callback, placed) in record.call.callbacks.iter().zip(placed.iter()) {
        let mut matching = plan
            .callback_materializations
            .iter()
            .filter(|row| row.destination == callback.destination);
        if matching.next().is_none() || matching.next().is_some() {
            return Err(invalid());
        }
        if let machine_code::CallbackAddressDestination::RecordField { placements, .. } =
            &placed.destination
            && callback.field_placements.as_ref() != Some(placements)
        {
            return Err(invalid());
        }
        let destination = placed.destination.clone();
        let encoding = match placed.encoding {
            machine_code::PlacedCallbackAddressEncoding::X86_64Relative32 {
                relocation_function_offset,
                ..
            } => machine_code::CallbackAddressEncoding::X86_64Relative32 {
                relocation_offset: usize::try_from(relocation_function_offset)
                    .map_err(|_| invalid())?,
            },
            machine_code::PlacedCallbackAddressEncoding::Aarch64PageAddress {
                page_relocation_function_offset,
                page_offset_relocation_function_offset,
                ..
            } => machine_code::CallbackAddressEncoding::Aarch64PageAddress {
                page_relocation_offset: usize::try_from(page_relocation_function_offset)
                    .map_err(|_| invalid())?,
                page_offset_relocation_offset: usize::try_from(
                    page_offset_relocation_function_offset,
                )
                .map_err(|_| invalid())?,
            },
        };
        custody.push(machine_code::CallbackAddressMaterialization {
            target: callback.clone(),
            destination,
            code_offset: usize::try_from(placed.code_function_offset).map_err(|_| invalid())?,
            byte_count: usize::try_from(placed.code_byte_count).map_err(|_| invalid())?,
            encoding,
        });
    }
    Ok(custody)
}

#[cfg(test)]
mod tests {
    use super::*;
    use machine_code::{PlacedBlockSpan, PlacedFunctionFragment, PlacedInstructionSpan};
    use selected_instructions::{
        MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId, SelectedInstructionId,
    };

    fn fragment(start: u64, sizes: &[u64]) -> PlacedFunctionFragment {
        let mut cursor = start;
        let instructions = sizes
            .iter()
            .enumerate()
            .map(|(index, &size)| {
                let row = PlacedInstructionSpan {
                    instruction: SelectedInstructionId(index as u32),
                    alternative: MachineAlternativeKey {
                        family: MachineAlternativeFamily::MaterializeI64,
                        variant: 0,
                    },
                    function_offset: cursor - start,
                    section_offset: cursor,
                    byte_count: size,
                };
                cursor += size;
                row
            })
            .collect();
        PlacedFunctionFragment {
            source_function_index: 0,
            machine: MachineId::new(1).unwrap(),
            section_offset: start,
            byte_count: cursor - start,
            blocks: vec![PlacedBlockSpan {
                block: SelectedBlockId(0),
                function_offset: 0,
                section_offset: start,
                byte_count: cursor - start,
                instructions,
            }],
        }
    }

    #[test]
    fn physical_transport_uses_current_spans_after_relayout() {
        let sequence = InstructionSpanSequence(vec![
            SelectedInstructionId(0),
            SelectedInstructionId(1),
            SelectedInstructionId(2),
        ]);
        assert_eq!(
            resolve_instruction_sequence(&fragment(32, &[7, 0, 3]), &sequence),
            Some((32, 10))
        );
        assert_eq!(
            resolve_instruction_sequence(&fragment(1024, &[2, 0, 3]), &sequence),
            Some((1024, 5))
        );
    }

    #[test]
    fn malformed_transport_cannot_hide_gaps_overlaps_or_duplicate_instruction_spans() {
        let sequence =
            InstructionSpanSequence(vec![SelectedInstructionId(0), SelectedInstructionId(1)]);
        for changed in [35, 37] {
            let mut rows = fragment(32, &[4, 4]);
            rows.blocks[0].instructions[1].section_offset = changed;
            assert_eq!(resolve_instruction_sequence(&rows, &sequence), None);
        }
        let mut rows = fragment(32, &[4, 4]);
        let duplicate = rows.blocks[0].instructions[0].clone();
        rows.blocks[0].instructions.push(duplicate);
        assert_eq!(resolve_instruction_sequence(&rows, &sequence), None);
        let mut rows = fragment(32, &[4, 4]);
        rows.blocks[0].instructions[0].section_offset = u64::MAX;
        assert_eq!(resolve_instruction_sequence(&rows, &sequence), None);
        assert_eq!(
            resolve_instruction_sequence(&fragment(32, &[4]), &sequence),
            None
        );
        assert_eq!(
            resolve_instruction_sequence(&fragment(32, &[4]), &InstructionSpanSequence(Vec::new())),
            None
        );
    }

    #[test]
    fn fragment_span_index_matches_linear_lookup_in_dense_and_sparse_modes() {
        let dense = fragment(32, &[7, 0, 3]);
        let dense_index = FragmentSpanIndex::build(&dense);
        assert!(matches!(dense_index, FragmentSpanIndex::Dense(_)));
        let seq = InstructionSpanSequence(vec![
            SelectedInstructionId(0),
            SelectedInstructionId(1),
            SelectedInstructionId(2),
        ]);
        assert_eq!(dense_index.resolve_sequence(&seq), Some((32, 10)));
        assert_eq!(dense_index.get(SelectedInstructionId(99)), None);

        // Force sparse sorted table via a large instruction ID.
        let mut sparse = fragment(100, &[4, 8]);
        sparse.blocks[0].instructions[1].instruction = SelectedInstructionId(50_000);
        let sparse_index = FragmentSpanIndex::build(&sparse);
        assert!(matches!(sparse_index, FragmentSpanIndex::Sorted(_)));
        assert_eq!(sparse_index.get(SelectedInstructionId(0)), Some((100, 4)));
        assert_eq!(
            sparse_index.get(SelectedInstructionId(50_000)),
            Some((104, 8))
        );
        assert_eq!(
            sparse_index.resolve_sequence(&InstructionSpanSequence(vec![
                SelectedInstructionId(0),
                SelectedInstructionId(50_000),
            ])),
            Some((100, 12))
        );

        // Duplicate instruction IDs must fail closed in both modes.
        let mut dup = sparse;
        let clone_row = dup.blocks[0].instructions[1].clone();
        dup.blocks[0].instructions.push(clone_row);
        let dup_index = FragmentSpanIndex::build(&dup);
        assert_eq!(dup_index.get(SelectedInstructionId(50_000)), None);
        assert_eq!(dup_index.get(SelectedInstructionId(0)), Some((100, 4)));
    }
}
