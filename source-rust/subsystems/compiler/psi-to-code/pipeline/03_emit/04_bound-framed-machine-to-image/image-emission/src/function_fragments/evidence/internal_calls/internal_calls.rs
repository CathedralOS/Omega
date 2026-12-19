//! Join closed internal-call plans to current instruction spans.

// We project each function's closed `PhysicalFunctionInternalCalls` plan onto
// the concrete instruction spans emitted in its `FunctionFragment`, producing
// `InternalUnitCallRecord` rows with verified `code_offset`, `byte_count`, and
// copied argument bytes.
//
// To avoid O(calls * instructions) scans on large functions without paying for
// hash maps, we build three small flat helpers on demand:
// - `FragmentInstructionIndex` scans fragment spans once; when instruction IDs
//   are already monotonic it binary-searches `spans` directly with zero extra
//   allocation, otherwise it sorts an `(id, row_index)` indirection table.
// - `RowStamp` deduplicates extent spans using a single `u64` bitmask for
//   fragments with <= 64 spans and an epoch-stamped `Vec<u32>` above that,
//   keeping `clear()` O(1) across arguments.
// - `AttributionSiteLookup` probes `row_hint` and `row_hint + 1` first for the
//   common sequential case, scans linearly for <= 8 rows, and lazily builds a
//   sorted `(site, row_index)` table for larger out-of-order tables while
//   preserving wrap-around from `row_hint`.
//
// Provenance: unit tests for copy-extent geometry live in `tests.rs`, and
// `site_lookup_tests` at the bottom of this file covers hint/wrap/duplicate
// behavior on large attribution tables.

use super::{Error, host};
use crate::object_input::ObjectEmissionInput;
use machine_code::internal_call_plans::*;
use machine_code::{
    InternalUnitCallArgumentRecord, InternalUnitCallRecord, InternalUnitScalarCallArgumentRecord,
    SemanticCodeAttribution,
};
use semantic_vocabulary::MachineId;

pub(super) fn error(error: InternalCallPlanError) -> Error {
    match error {
        InternalCallPlanError::Mismatch(reason) => Error::Mismatch(reason),
        InternalCallPlanError::Unsupported(reason) => Error::Unsupported(reason),
        InternalCallPlanError::Overflow => Error::Overflow,
    }
}

pub(super) fn plan(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<&PhysicalFunctionInternalCalls, Error> {
    source
        .emission_facts()
        .physical
        .internal_calls
        .function(machine)
        .map_err(error)
}

pub(super) fn publication(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<&InternalCallPublication, Error> {
    plan(source, machine)?
        .publication
        .as_ref()
        .map_err(|reason| error(*reason))
}

struct FragmentInstructionIndex<'a> {
    spans: Vec<&'a machine_code::FunctionFragmentInstructionSpan>, // All instruction spans in fragment order.
    by_id: Vec<(selected_instructions::SelectedInstructionId, usize)>, // Empty when `spans` is already sorted by `instruction` ID.
}

impl<'a> FragmentInstructionIndex<'a> {
    fn new(fragment: &'a machine_code::FunctionFragment) -> Self {
        let estimated: usize = fragment
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum();
        let mut spans = Vec::with_capacity(estimated);
        let mut spans_sorted = true;
        let mut prev_id: Option<selected_instructions::SelectedInstructionId> = None;
        for span in fragment.instructions() {
            if let Some(previous) = prev_id
                && span.instruction < previous
            {
                spans_sorted = false;
            }
            prev_id = Some(span.instruction);
            spans.push(span);
        }
        let by_id = if spans_sorted {
            Vec::new()
        } else {
            let mut entries: Vec<_> = spans
                .iter()
                .enumerate()
                .map(|(row_index, span)| (span.instruction, row_index))
                .collect();
            entries.sort_unstable_by_key(|(id, _)| *id);
            entries
        };
        Self { spans, by_id }
    }

    fn lookup(
        &self,
        id: selected_instructions::SelectedInstructionId,
    ) -> Result<(usize, &'a machine_code::FunctionFragmentInstructionSpan), Error> {
        if self.by_id.is_empty() {
            let position = self.spans.partition_point(|span| span.instruction < id);
            let Some(&span) = self.spans.get(position) else {
                return Err(Error::Mismatch("Unit call has no instruction span"));
            };
            if span.instruction != id {
                return Err(Error::Mismatch("Unit call has no instruction span"));
            }
            if self
                .spans
                .get(position + 1)
                .is_some_and(|next| next.instruction == id)
            {
                return Err(Error::Mismatch("Unit call has duplicate instruction spans"));
            }
            return Ok((position, span));
        }
        let position = self.by_id.partition_point(|(entry_id, _)| *entry_id < id);
        let Some(&(found_id, row_index)) = self.by_id.get(position) else {
            return Err(Error::Mismatch("Unit call has no instruction span"));
        };
        if found_id != id {
            return Err(Error::Mismatch("Unit call has no instruction span"));
        }
        if self
            .by_id
            .get(position + 1)
            .is_some_and(|(next_id, _)| *next_id == id)
        {
            return Err(Error::Mismatch("Unit call has duplicate instruction spans"));
        }
        Ok((row_index, self.spans[row_index]))
    }
}

struct RowStamp {
    inline_mask: u64, // Used when `stamps` is empty (fragment has <= 64 spans).
    stamps: Vec<u32>, // One epoch slot per span when `row_count > 64`.
    epoch: u32, // Never 0; incremented on `clear()` so we avoid zeroing `stamps` each argument.
}

impl RowStamp {
    fn new(row_count: usize) -> Self {
        if row_count <= u64::BITS as usize {
            Self {
                inline_mask: 0,
                stamps: Vec::new(),
                epoch: 1,
            }
        } else {
            Self {
                inline_mask: 0,
                stamps: vec![0; row_count],
                epoch: 1,
            }
        }
    }

    fn clear(&mut self) {
        self.inline_mask = 0;
        if !self.stamps.is_empty() {
            self.epoch = self.epoch.wrapping_add(1);
            if self.epoch == 0 {
                self.stamps.fill(0);
                self.epoch = 1;
            }
        }
    }

    fn mark(&mut self, row_index: usize) -> bool {
        if self.stamps.is_empty() {
            let bit = 1u64 << row_index;
            if self.inline_mask & bit != 0 {
                return false;
            }
            self.inline_mask |= bit;
            return true;
        }
        if self.stamps[row_index] == self.epoch {
            return false;
        }
        self.stamps[row_index] = self.epoch;
        true
    }
}

struct ArgumentExtentScratch {
    seen_rows: RowStamp, // Detects duplicate instruction IDs within one argument's `extent`.
    spans: Vec<(usize, usize)>, // `(offset, byte_count)` pairs for `extent` spans.
    transfer_rows: Vec<(usize, usize, usize)>, // `(row_index, offset, byte_count)` for `transfers`.
}

impl ArgumentExtentScratch {
    fn new(row_count: usize) -> Self {
        Self {
            seen_rows: RowStamp::new(row_count),
            spans: Vec::new(),
            transfer_rows: Vec::new(),
        }
    }
}

#[cfg(test)]
fn argument_extent(
    fragment: &machine_code::FunctionFragment,
    plan: &PhysicalArgumentSpan,
    call: &machine_code::FunctionFragmentInstructionSpan,
) -> Result<(usize, usize), Error> {
    let index = FragmentInstructionIndex::new(fragment);
    let mut scratch = None;
    argument_extent_with_index(fragment, &index, &mut scratch, plan, call)
}

fn argument_extent_with_index(
    fragment: &machine_code::FunctionFragment,
    index: &FragmentInstructionIndex<'_>,
    scratch: &mut Option<ArgumentExtentScratch>,
    plan: &PhysicalArgumentSpan,
    call: &machine_code::FunctionFragmentInstructionSpan,
) -> Result<(usize, usize), Error> {
    let PhysicalArgumentSpan::Copy { extent, transfers } = plan else {
        let start = host(call.offset)?;
        let end = start.checked_add(call.bytes.len()).ok_or(Error::Overflow)?;
        if fragment.bytes.get(start..end) != Some(call.bytes.as_slice()) {
            return Err(Error::Mismatch(
                "call instruction span differs from function bytes",
            ));
        }
        return Ok((start, call.bytes.len()));
    };
    let invalid =
        || Error::Mismatch("owned argument copy differs from physical memory obligations");
    // Fast path for the common single-instruction copy: avoids allocating or
    // touching `ArgumentExtentScratch` when one extent span and one transfer
    // span cover the exact same byte interval.
    if extent.len() == 1 && transfers.len() == 1 {
        let (_, ext_span) = index.lookup(extent[0])?;
        let start = host(ext_span.offset)?;
        let end = start
            .checked_add(ext_span.bytes.len())
            .ok_or(Error::Overflow)?;
        let (_, tr_span) = index.lookup(transfers[0]).map_err(|_| invalid())?;
        if tr_span.bytes.is_empty() {
            return Err(invalid());
        }
        let tr_start = host(tr_span.offset)?;
        let tr_end = tr_start
            .checked_add(tr_span.bytes.len())
            .ok_or(Error::Overflow)?;
        if tr_start != start || tr_end != end {
            return Err(invalid());
        }
        return Ok((start, ext_span.bytes.len()));
    }
    let scratch = scratch.get_or_insert_with(|| ArgumentExtentScratch::new(index.spans.len()));
    scratch.spans.clear();
    scratch.spans.reserve(extent.len());
    scratch.seen_rows.clear();
    let mut spans_sorted = true;
    for id in extent {
        let (row_index, span) = index.lookup(*id)?;
        if !scratch.seen_rows.mark(row_index) {
            return Err(invalid());
        }
        let entry = (host(span.offset)?, span.bytes.len());
        if let Some(&prev) = scratch.spans.last()
            && entry < prev
        {
            spans_sorted = false;
        }
        scratch.spans.push(entry);
    }
    if !spans_sorted {
        scratch.spans.sort_unstable();
    }
    let start = scratch.spans.first().ok_or_else(invalid)?.0;
    let mut end = start;
    for &(offset, size) in &scratch.spans {
        if offset < end {
            return Err(invalid());
        }
        end = offset.checked_add(size).ok_or(Error::Overflow)?;
    }
    // Read/write transports independently delimit the publication interval.
    scratch.transfer_rows.clear();
    scratch.transfer_rows.reserve(transfers.len());
    let mut transfers_sorted = true;
    for id in transfers {
        let (row_index, span) = index.lookup(*id).map_err(|_| invalid())?;
        if span.bytes.is_empty() {
            return Err(invalid());
        }
        if let Some(&(prev_row, _, _)) = scratch.transfer_rows.last()
            && row_index < prev_row
        {
            transfers_sorted = false;
        }
        scratch
            .transfer_rows
            .push((row_index, host(span.offset)?, span.bytes.len()));
    }
    if !transfers_sorted {
        scratch
            .transfer_rows
            .sort_unstable_by_key(|(row_index, _, _)| *row_index);
    }
    let mut previous_row = None;
    let mut first = None;
    let mut transfer_end = 0;
    for &(row_index, offset, size) in &scratch.transfer_rows {
        if previous_row == Some(row_index) {
            return Err(invalid());
        }
        previous_row = Some(row_index);
        if first.is_some() && offset < transfer_end {
            return Err(invalid());
        }
        first.get_or_insert(offset);
        transfer_end = offset.checked_add(size).ok_or(Error::Overflow)?;
    }
    if first != Some(start) || transfer_end != end {
        return Err(invalid());
    }
    Ok((start, end.checked_sub(start).ok_or(Error::Overflow)?))
}

struct AttributionSiteLookup<'a> {
    rows: &'a [SemanticCodeAttribution],
    row_hint: usize, // Cursor biased toward sequential call order; also anchors duplicate-site wrap-around.
    by_site: Option<Vec<(machine_code::SemanticCodeSite, usize)>>, // Lazily built only when `rows.len() > 8` and sequential probes miss.
}

impl<'a> AttributionSiteLookup<'a> {
    fn new(rows: &'a [SemanticCodeAttribution]) -> Self {
        Self {
            rows,
            row_hint: 0,
            by_site: None,
        }
    }

    fn find(
        &mut self,
        site: machine_code::SemanticCodeSite,
    ) -> Option<&'a SemanticCodeAttribution> {
        if self.rows.is_empty() {
            return None;
        }
        if self
            .rows
            .get(self.row_hint)
            .is_some_and(|row| row.site == site)
        {
            return Some(&self.rows[self.row_hint]);
        }
        if self
            .rows
            .get(self.row_hint + 1)
            .is_some_and(|row| row.site == site)
        {
            self.row_hint += 1;
            return Some(&self.rows[self.row_hint]);
        }
        if self.rows.len() <= 8 {
            if let Some(offset) = self.rows[self.row_hint..]
                .iter()
                .position(|row| row.site == site)
            {
                self.row_hint += offset;
                return Some(&self.rows[self.row_hint]);
            }
            if let Some(position) = self.rows[..self.row_hint]
                .iter()
                .position(|row| row.site == site)
            {
                self.row_hint = position;
                return Some(&self.rows[self.row_hint]);
            }
            return None;
        }
        let rows = self.rows;
        let entries = self.by_site.get_or_insert_with(|| {
            let mut entries: Vec<_> = rows
                .iter()
                .enumerate()
                .map(|(row_index, row)| (row.site, row_index))
                .collect();
            entries.sort_unstable();
            entries
        });
        let start = entries.partition_point(|&(entry_site, _)| entry_site < site);
        if start >= entries.len() || entries[start].0 != site {
            return None;
        }
        let end = start + entries[start..].partition_point(|&(entry_site, _)| entry_site == site);
        let matching = &entries[start..end];
        let hint_offset = matching.partition_point(|&(_, row_index)| row_index < self.row_hint);
        let chosen = matching.get(hint_offset).unwrap_or(&matching[0]).1;
        self.row_hint = chosen;
        Some(&self.rows[chosen])
    }
}

pub(super) fn place_calls(
    source: &ObjectEmissionInput,
    machine: MachineId,
    rows: &[SemanticCodeAttribution],
) -> Result<Vec<InternalUnitCallRecord>, Error> {
    let plan = publication(source, machine)?;
    let fragment = super::structural::fragment(source, machine)?;
    if plan.calls.is_empty() {
        return Ok(Vec::new());
    }
    let index = FragmentInstructionIndex::new(fragment);
    let mut scratch = None;
    let mut site_lookup = AttributionSiteLookup::new(rows);
    let mut placed = Vec::with_capacity(plan.calls.len());
    for plan in &plan.calls {
        let site = match plan.owner {
            target_vocabulary::CallSiteOwner::Operation(operation) => {
                machine_code::SemanticCodeSite::Operation(operation)
            }
            target_vocabulary::CallSiteOwner::InvokeNoNormal(edge)
            | target_vocabulary::CallSiteOwner::CleanupAction { edge, .. } => {
                machine_code::SemanticCodeSite::Edge(edge)
            }
            target_vocabulary::CallSiteOwner::ExternalCompletion(_)
            | target_vocabulary::CallSiteOwner::Installation { .. } => {
                return Err(Error::Mismatch("Unit call has no attributed span"));
            }
        };
        let attribution = site_lookup
            .find(site)
            .ok_or(Error::Mismatch("Unit call has no attributed span"))?;
        let (_, call) = index.lookup(plan.instruction)?;
        if call
            .internal_machine_fixup
            .as_ref()
            .is_none_or(|fixup| fixup.callee != plan.target)
        {
            return Err(Error::Mismatch(
                "Unit call fixup differs from current target",
            ));
        }
        let code_offset = host(call.offset)?;
        let scalar_arguments = plan
            .scalar_arguments
            .iter()
            .map(|argument| InternalUnitScalarCallArgumentRecord {
                parameter_index: argument.parameter_index,
                source: argument.source,
                destination: argument.destination.clone(),
                code_offset,
                byte_count: call.bytes.len(),
            })
            .collect();
        let mut arguments = Vec::with_capacity(plan.arguments.len());
        for argument in &plan.arguments {
            let (code_offset, byte_count) =
                argument_extent_with_index(fragment, &index, &mut scratch, &argument.span, call)?;
            let end = code_offset.checked_add(byte_count).ok_or(Error::Overflow)?;
            let bytes = fragment
                .bytes
                .get(code_offset..end)
                .ok_or(Error::Mismatch("argument extent exceeds function"))?
                .to_vec();
            arguments.push(InternalUnitCallArgumentRecord {
                place: argument.place,
                access: argument.access,
                path: argument.path.clone(),
                root_structural_type: argument.root_structural_type,
                structural_type: argument.structural_type,
                shape: argument.shape,
                source_byte_offset: argument.source_byte_offset,
                source_location: argument.source_location,
                call_stack_bytes: argument.call_stack_bytes,
                fixed_array_length: argument.fixed_array_length,
                element_stride: argument.element_stride,
                source: argument.source.clone(),
                destination: argument.destination.clone(),
                code_offset,
                byte_count,
                bytes,
            });
        }
        placed.push(InternalUnitCallRecord {
            source: plan.source.clone(),
            owner: plan.owner,
            target: plan.target,
            result: plan.semantic_result.map(|result| result.scalar_type),
            semantic_result: plan.semantic_result,
            scalar_arguments,
            arguments,
            claim_transfers: plan.claim_transfers.clone(),
            operation_ordinal: attribution.operation_ordinal,
            code_offset,
            byte_count: call.bytes.len(),
        });
    }
    Ok(placed)
}

#[cfg(test)]
mod site_lookup_tests {
    use super::*;
    use semantic_vocabulary::{EdgeId, OperationId};

    fn make_row(
        site: machine_code::SemanticCodeSite,
        start_offset: usize,
    ) -> SemanticCodeAttribution {
        SemanticCodeAttribution {
            site,
            operation_ordinal: 0,
            code_offset: start_offset,
            byte_count: 4,
        }
    }

    #[test]
    fn attribution_site_lookup_matches_hint_wrap_and_duplicates_over_large_tables() {
        let op =
            |raw: u64| machine_code::SemanticCodeSite::Operation(OperationId::new(raw).unwrap());
        let edge = |raw: u64| machine_code::SemanticCodeSite::Edge(EdgeId::new(raw).unwrap());
        let mut rows = Vec::new();
        for idx in 1u64..=12u64 {
            rows.push(make_row(op(idx * 10), (idx as usize) * 4));
        }
        // Duplicate site op(30) at index 12 and an edge at index 13.
        rows.push(make_row(op(30), 100));
        rows.push(make_row(edge(7), 104));

        let mut lookup = AttributionSiteLookup::new(&rows);
        // Fast sequential hit at hint 0 -> 1.
        assert_eq!(lookup.find(op(10)).unwrap().code_offset, 4);
        assert_eq!(lookup.find(op(20)).unwrap().code_offset, 8);
        assert!(lookup.by_site.is_none());

        // Out-of-order jump builds sorted index, picks >= hint (row 12 for op(30) after row 8).
        assert_eq!(lookup.find(op(90)).unwrap().code_offset, 36);
        assert!(lookup.by_site.is_some());
        assert_eq!(lookup.find(op(30)).unwrap().code_offset, 100);
        // Hint is now 12; searching op(20) wraps to row 1.
        assert_eq!(lookup.find(op(20)).unwrap().code_offset, 8);
        // Missing site returns None.
        assert!(lookup.find(edge(99)).is_none());
        assert_eq!(lookup.find(edge(7)).unwrap().code_offset, 104);
    }
}

#[cfg(test)]
mod tests;
