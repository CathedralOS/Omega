// We produce and validate canonical `SemanticCodeAttribution` rows mapping authored
// `OperationId` and control `EdgeId` sites to exact machine-code byte intervals in a
// `FunctionFragment`.
//
// `produce_current` collects every instruction's provenance operations and semantic control
// edges (conditional fallthroughs emit zero-byte anchors at `when_fallthrough_offset`), sorts
// by `(operation_ordinal, site, code_offset, byte_count)` so sibling edges sharing an ordinal
// cannot split one another's contiguous runs, coalesces adjacent spans per site while rejecting
// overlaps, and re-sorts into canonical `(operation_ordinal, code_offset, byte_count)` order.
//
// `validate_current` checks each row's published ordinal, verifies maximal non-overlapping
// intervals per site (`prev_end < row.code_offset`) via `SiteEndIndex`, confirms exact byte
// coverage against `PhysicalSpans` (falling back to a linear scan on unordered fragments),
// enforces strictly increasing `(operation_ordinal, code_offset)` order, and verifies that
// every instruction's operations and control edges are covered.

use super::{Error, host};
use crate::order::strictly_increasing;
use machine_code::{
    FunctionFragment, FunctionFragmentBranchEvidence, FunctionFragmentControlProvenance as Control,
    SemanticCodeAttribution, SemanticCodeSite,
};
use selected_instructions::SelectedSuccessorRole;

fn semantic_edge(
    successor: &machine_code::FunctionFragmentSuccessorProvenance,
) -> Result<semantic_vocabulary::EdgeId, Error> {
    successor
        .psi_edge
        .ok_or(Error::Mismatch("semantic successor lost its authored edge"))
}

fn implementation_successor(
    successor: &machine_code::FunctionFragmentSuccessorProvenance,
    provenance: &selected_instructions::SelectedInstructionProvenance,
) -> bool {
    if !successor.work.is_empty() || !successor.bindings.is_empty() {
        return false;
    }
    match successor.role {
        SelectedSuccessorRole::CaseDispatchContinuation => successor.psi_edge.is_some(),
        SelectedSuccessorRole::OperationContinuation { operation } => {
            successor.psi_edge.is_none()
                && provenance.operations.contains(&operation)
                && provenance.edges.is_empty()
                && provenance.work.is_empty()
        }
        SelectedSuccessorRole::Semantic | SelectedSuccessorRole::EdgeTransferContinuation => false,
    }
}

pub(super) fn ordinal(
    source: &target_vocabulary::NativeFunctionPublication,
    site: SemanticCodeSite,
) -> Result<usize, Error> {
    let ordinal = source.ordinal(site).ok_or(Error::Mismatch(
        "fragment semantic site has no unique authored ordinal",
    ))?;
    usize::try_from(ordinal).map_err(|_| Error::Overflow)
}

pub(super) fn produce_current(
    fragment: &FunctionFragment,
    source: &target_vocabulary::NativeFunctionPublication,
) -> Result<Vec<SemanticCodeAttribution>, Error> {
    let estimated: usize = fragment
        .blocks
        .iter()
        .map(|block| block.instructions.len())
        .sum();
    let mut rows: Vec<SemanticCodeAttribution> = Vec::with_capacity(estimated);
    let mut mru0: Option<(SemanticCodeSite, usize)> = None;
    let mut mru1: Option<(SemanticCodeSite, usize)> = None;
    for instruction in fragment.instructions() {
        let offset = host(instruction.offset)?;
        let length = instruction.bytes.len();
        let mut push =
            |site: SemanticCodeSite, code_offset: usize, byte_count: usize| -> Result<(), Error> {
                // Fast inline coalescing: consecutive instructions emitted for the same
                // Psi operation/edge extend the trailing interval directly without
                // re-querying `ordinal` or inflating the subsequent sort.
                if let Some(last) = rows.last_mut()
                    && last.site == site
                    && last.code_offset.checked_add(last.byte_count) == Some(code_offset)
                {
                    last.byte_count = last
                        .byte_count
                        .checked_add(byte_count)
                        .ok_or(Error::Overflow)?;
                    return Ok(());
                }
                let operation_ordinal = if let Some((cached_site, cached_ord)) = mru0
                    && cached_site == site
                {
                    cached_ord
                } else if let Some((cached_site, cached_ord)) = mru1
                    && cached_site == site
                {
                    mru1 = mru0;
                    mru0 = Some((site, cached_ord));
                    cached_ord
                } else {
                    let ord = ordinal(source, site)?;
                    mru1 = mru0;
                    mru0 = Some((site, ord));
                    ord
                };
                rows.push(SemanticCodeAttribution {
                    site,
                    operation_ordinal,
                    code_offset,
                    byte_count,
                });
                Ok(())
            };
        for operation in &instruction.provenance.operations {
            push(SemanticCodeSite::Operation(*operation), offset, length)?;
        }
        match &instruction.control {
            Control::OperationTrap { operation } => {
                if instruction.provenance.operations.as_slice() != [*operation]
                    || !instruction.provenance.edges.is_empty()
                    || !instruction.provenance.work.is_empty()
                {
                    return Err(Error::Mismatch(
                        "operation trap changed its owning occurrence",
                    ));
                }
            }
            Control::EliminateEmpty { psi_edge }
            | Control::Crash { psi_edge, .. }
            | Control::PrivilegeExit { psi_edge } => {
                push(SemanticCodeSite::Edge(*psi_edge), offset, length)?
            }
            Control::HostedExitProcess { completion_edge } => {
                push(SemanticCodeSite::Edge(*completion_edge), offset, length)?;
            }
            Control::Return { psi_return_edge }
            | Control::TailCall {
                psi_return_edge, ..
            } => push(SemanticCodeSite::Edge(*psi_return_edge), offset, length)?,
            Control::Jump { successor } if successor.role == SelectedSuccessorRole::Semantic => {
                push(
                    SemanticCodeSite::Edge(semantic_edge(successor)?),
                    offset,
                    length,
                )?
            }
            Control::Jump { successor } => {
                if matches!(
                    successor.role,
                    SelectedSuccessorRole::OperationContinuation { .. }
                ) && !implementation_successor(successor, &instruction.provenance)
                {
                    return Err(Error::Mismatch(
                        "operation jump changed its owning occurrence",
                    ));
                }
            }
            Control::ConditionalBranch {
                when_taken,
                when_fallthrough,
                ..
            } => {
                if [when_taken, when_fallthrough].iter().any(|successor| {
                    successor.role != SelectedSuccessorRole::Semantic
                        && !implementation_successor(successor, &instruction.provenance)
                }) {
                    return Err(Error::Mismatch(
                        "conditional successor has nonsemantic attribution role",
                    ));
                }
                if when_taken.role == SelectedSuccessorRole::Semantic {
                    push(
                        SemanticCodeSite::Edge(semantic_edge(when_taken)?),
                        offset,
                        length,
                    )?;
                }
                let Some(branch) = instruction.branch.as_deref() else {
                    return Err(Error::Mismatch("conditional has no decoded branch"));
                };
                let FunctionFragmentBranchEvidence::Conditional(branch) = branch else {
                    return Err(Error::Mismatch("conditional has jump evidence"));
                };
                if when_fallthrough.role == SelectedSuccessorRole::Semantic {
                    push(
                        SemanticCodeSite::Edge(semantic_edge(when_fallthrough)?),
                        host(branch.when_fallthrough_offset)?,
                        0,
                    )?;
                }
            }
            Control::InternalCall { owner, .. } => {
                if let Some(edge) = owner.edge() {
                    push(SemanticCodeSite::Edge(edge), offset, length)?;
                }
            }
            Control::NormalizedForeignCall {
                invocation_site, ..
            } => {
                if let semantic_vocabulary::InvocationSite::ExternalCompletion(edge) =
                    invocation_site
                {
                    push(SemanticCodeSite::Edge(*edge), offset, length)?;
                }
            }
            Control::None => {
                for edge in &instruction.provenance.edges {
                    push(SemanticCodeSite::Edge(*edge), offset, length)?;
                }
            }
        }
    }
    // Sibling edges can share an ordinal. An anchor from one edge must
    // not split a contiguous run of bytes owned by another edge.
    if !rows.is_sorted_by_key(|row| {
        (
            row.operation_ordinal,
            row.site,
            row.code_offset,
            row.byte_count,
        )
    }) {
        rows.sort_unstable_by_key(|row| {
            (
                row.operation_ordinal,
                row.site,
                row.code_offset,
                row.byte_count,
            )
        });
    }
    rows.dedup();
    let mut write_index = 0usize;
    for read_index in 0..rows.len() {
        let row = rows[read_index];
        if write_index > 0 && rows[write_index - 1].site == row.site {
            let previous = &mut rows[write_index - 1];
            let end = previous
                .code_offset
                .checked_add(previous.byte_count)
                .ok_or(Error::Overflow)?;
            if row.code_offset < end {
                return Err(Error::Mismatch("semantic physical intervals overlap"));
            }
            if row.code_offset == end {
                previous.byte_count = previous
                    .byte_count
                    .checked_add(row.byte_count)
                    .ok_or(Error::Overflow)?;
                continue;
            }
        }
        rows[write_index] = row;
        write_index += 1;
    }
    rows.truncate(write_index);
    if !rows.is_sorted_by_key(|row| (row.operation_ordinal, row.code_offset, row.byte_count)) {
        rows.sort_unstable_by_key(|row| (row.operation_ordinal, row.code_offset, row.byte_count));
    }
    Ok(rows)
}

fn hash_semantic_code_site(site: SemanticCodeSite) -> usize {
    let raw = match site {
        SemanticCodeSite::Operation(operation) => operation.get() << 1,
        SemanticCodeSite::Edge(edge) => (edge.get() << 1) | 1,
    };
    let mut mixed = raw.wrapping_add(0x9e37_79b9_7f4a_7c15);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (mixed ^ (mixed >> 31)) as usize
}

// Open-addressed per-site last-end tracker with splitmix64 hashing and a 1-entry MRU cache;
// stays linear for <= 8 sites to avoid allocating a bucket table, and stores `entry_index + 1`
// in `buckets` so `0` acts as the empty sentinel.
struct SiteEndIndex {
    entries: Vec<(SemanticCodeSite, usize)>,
    buckets: Vec<usize>,
    last: Option<(SemanticCodeSite, usize)>,
}

impl SiteEndIndex {
    fn new(expected_rows: usize) -> Self {
        let buckets = if expected_rows > 8 {
            vec![0usize; (expected_rows * 2).next_power_of_two()]
        } else {
            Vec::new()
        };
        Self {
            entries: Vec::with_capacity(expected_rows.min(64)),
            buckets,
            last: None,
        }
    }

    fn get(&self, site: SemanticCodeSite) -> Option<usize> {
        if let Some((last_site, last_end)) = self.last
            && last_site == site
        {
            return Some(last_end);
        }
        if self.buckets.is_empty() {
            return self
                .entries
                .iter()
                .find(|&&(entry_site, _)| entry_site == site)
                .map(|&(_, end)| end);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = hash_semantic_code_site(site) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                return None;
            }
            let (entry_site, end) = self.entries[entry - 1];
            if entry_site == site {
                return Some(end);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn record(&mut self, site: SemanticCodeSite, end: usize) {
        self.last = Some((site, end));
        if self.buckets.is_empty() {
            if let Some((_, stored_end)) = self
                .entries
                .iter_mut()
                .find(|(entry_site, _)| *entry_site == site)
            {
                *stored_end = end;
                return;
            }
            self.entries.push((site, end));
            if self.entries.len() > 8 {
                self.rehash(32);
            }
            return;
        }
        if self.entries.len() * 2 >= self.buckets.len() {
            self.rehash(self.buckets.len() * 2);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = hash_semantic_code_site(site) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                self.entries.push((site, end));
                self.buckets[slot] = self.entries.len();
                return;
            }
            if self.entries[entry - 1].0 == site {
                self.entries[entry - 1].1 = end;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn rehash(&mut self, bucket_count: usize) {
        let mask = bucket_count - 1;
        let mut buckets = vec![0usize; bucket_count];
        for (entry_index, &(site, _)) in self.entries.iter().enumerate() {
            let mut slot = hash_semantic_code_site(site) & mask;
            while buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = entry_index + 1;
        }
        self.buckets = buckets;
    }
}

// Avoids heap allocation for the common 0/1/2-edge control forms while borrowing the
// provenance slice directly for `Control::None`.
enum ControlEdges<'inputs> {
    Empty,
    One(semantic_vocabulary::EdgeId),
    Two(semantic_vocabulary::EdgeId, semantic_vocabulary::EdgeId),
    Slice(&'inputs [semantic_vocabulary::EdgeId]),
}

impl<'inputs> ControlEdges<'inputs> {
    fn try_for_each(
        self,
        mut visit: impl FnMut(semantic_vocabulary::EdgeId) -> Result<(), Error>,
    ) -> Result<(), Error> {
        match self {
            Self::Empty => Ok(()),
            Self::One(edge) => visit(edge),
            Self::Two(first, second) => {
                visit(first)?;
                visit(second)
            }
            Self::Slice(edges) => {
                for &edge in edges {
                    visit(edge)?;
                }
                Ok(())
            }
        }
    }
}

pub(super) fn validate_current(
    fragment: &FunctionFragment,
    source: &target_vocabulary::NativeFunctionPublication,
    rows: &[SemanticCodeAttribution],
) -> Result<(), Error> {
    let physical = PhysicalSpans::prepare(fragment);
    let attributed = AttributionRows::new(rows);
    let mut previous_ends = SiteEndIndex::new(rows.len());
    for row in rows {
        let prev_end = previous_ends.get(row.site);
        if ordinal(source, row.site)? != row.operation_ordinal
            || prev_end.is_some_and(|end| end >= row.code_offset)
            || !match &physical {
                Some(physical) => physical.interval_is_exact(row)?,
                None => interval_is_exact(fragment, row)?,
            }
        {
            return Err(Error::Mismatch(
                "object semantic interval differs from its physical spans",
            ));
        }
        // Only accepted rows enter this prefix; their interval ends are finite.
        let end = row
            .code_offset
            .checked_add(row.byte_count)
            .ok_or(Error::Overflow)?;
        previous_ends.record(row.site, end);
    }
    if !strictly_increasing(rows, |row| (row.operation_ordinal, row.code_offset)) {
        return Err(Error::Mismatch(
            "object semantic attribution order is not canonical",
        ));
    }
    for instruction in fragment.instructions() {
        let present = |site, offset, length| {
            attributed.any_at(site, |row| {
                row.code_offset <= offset
                    && offset.checked_add(length).is_some_and(|end| {
                        row.code_offset
                            .checked_add(row.byte_count)
                            .is_some_and(|row_end| end <= row_end)
                    })
            })
        };
        for operation in &instruction.provenance.operations {
            if !present(
                SemanticCodeSite::Operation(*operation),
                host(instruction.offset)?,
                instruction.bytes.len(),
            ) {
                return Err(Error::Mismatch("object omits an attributed operation"));
            }
        }
        let edges = match &instruction.control {
            Control::OperationTrap { operation } => {
                if instruction.provenance.operations.as_slice() != [*operation]
                    || !instruction.provenance.edges.is_empty()
                    || !instruction.provenance.work.is_empty()
                {
                    return Err(Error::Mismatch(
                        "operation trap changed its owning occurrence",
                    ));
                }
                ControlEdges::Empty
            }
            Control::EliminateEmpty { psi_edge }
            | Control::Crash { psi_edge, .. }
            | Control::PrivilegeExit { psi_edge } => ControlEdges::One(*psi_edge),
            Control::HostedExitProcess { completion_edge } => ControlEdges::One(*completion_edge),
            Control::Return { psi_return_edge }
            | Control::TailCall {
                psi_return_edge, ..
            } => ControlEdges::One(*psi_return_edge),
            Control::Jump { successor } => {
                if successor.role == SelectedSuccessorRole::Semantic {
                    ControlEdges::One(semantic_edge(successor)?)
                } else {
                    if matches!(
                        successor.role,
                        SelectedSuccessorRole::OperationContinuation { .. }
                    ) && !implementation_successor(successor, &instruction.provenance)
                    {
                        return Err(Error::Mismatch(
                            "operation jump changed its owning occurrence",
                        ));
                    }
                    ControlEdges::Empty
                }
            }
            Control::ConditionalBranch {
                when_taken,
                when_fallthrough,
                ..
            } => {
                if [when_taken, when_fallthrough].iter().any(|successor| {
                    successor.role != SelectedSuccessorRole::Semantic
                        && !implementation_successor(successor, &instruction.provenance)
                }) {
                    return Err(Error::Mismatch(
                        "conditional successor has nonsemantic attribution role",
                    ));
                }
                let taken = (when_taken.role == SelectedSuccessorRole::Semantic)
                    .then(|| semantic_edge(when_taken))
                    .transpose()?;
                let fallthrough = (when_fallthrough.role == SelectedSuccessorRole::Semantic)
                    .then(|| semantic_edge(when_fallthrough))
                    .transpose()?;
                match (taken, fallthrough) {
                    (Some(first), Some(second)) => ControlEdges::Two(first, second),
                    (Some(edge), None) | (None, Some(edge)) => ControlEdges::One(edge),
                    (None, None) => ControlEdges::Empty,
                }
            }
            Control::InternalCall { owner, .. } => match owner.edge() {
                Some(edge) => ControlEdges::One(edge),
                None => ControlEdges::Empty,
            },
            Control::NormalizedForeignCall {
                invocation_site, ..
            } => match invocation_site {
                semantic_vocabulary::InvocationSite::InvokeNoNormal(_)
                | semantic_vocabulary::InvocationSite::Cleanup { .. } => {
                    return Err(Error::Mismatch(
                        "foreign invocation names a module invocation edge",
                    ));
                }
                semantic_vocabulary::InvocationSite::Operation(_) => ControlEdges::Empty,
                semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => {
                    ControlEdges::One(*edge)
                }
            },
            Control::None => ControlEdges::Slice(&instruction.provenance.edges),
        };
        let instruction_offset = host(instruction.offset)?;
        let instruction_end = instruction_offset
            .checked_add(instruction.bytes.len())
            .ok_or(Error::Overflow)?;
        edges.try_for_each(|edge| {
            if let Control::ConditionalBranch {
                when_fallthrough, ..
            } = &instruction.control
                && when_fallthrough.role == SelectedSuccessorRole::Semantic
                && when_fallthrough.psi_edge == Some(edge)
                && let Some(FunctionFragmentBranchEvidence::Conditional(branch)) =
                    instruction.branch.as_deref()
                && present(
                    SemanticCodeSite::Edge(edge),
                    host(branch.when_fallthrough_offset)?,
                    0,
                )
            {
                return Ok(());
            }
            if !attributed.any_at(SemanticCodeSite::Edge(edge), |row| {
                supports(instruction, row.site, row.code_offset, row.byte_count)
                    || (supports(
                        instruction,
                        row.site,
                        instruction_offset,
                        instruction.bytes.len(),
                    ) && row.code_offset <= instruction_offset
                        && row
                            .code_offset
                            .checked_add(row.byte_count)
                            .is_some_and(|end| instruction_end <= end))
            }) {
                return Err(Error::Mismatch("object omits an attributed control edge"));
            }
            Ok(())
        })?;
    }
    Ok(())
}

enum AttributionRows<'inputs> {
    DirectSorted(&'inputs [SemanticCodeAttribution]),
    SortedIndex(Vec<&'inputs SemanticCodeAttribution>),
}

impl<'inputs> AttributionRows<'inputs> {
    fn new(rows: &'inputs [SemanticCodeAttribution]) -> Self {
        if rows.is_sorted_by_key(|row| row.site) {
            Self::DirectSorted(rows)
        } else {
            let mut sorted: Vec<_> = rows.iter().collect();
            sorted.sort_unstable_by_key(|row| row.site);
            Self::SortedIndex(sorted)
        }
    }

    fn any_at(
        &self,
        site: SemanticCodeSite,
        mut predicate: impl FnMut(&SemanticCodeAttribution) -> bool,
    ) -> bool {
        match self {
            Self::DirectSorted(rows) => {
                let first = rows.partition_point(|row| row.site < site);
                let count = rows[first..].partition_point(|row| row.site == site);
                rows[first..first + count].iter().any(&mut predicate)
            }
            Self::SortedIndex(rows) => {
                let first = rows.partition_point(|row| row.site < site);
                let count = rows[first..].partition_point(|row| row.site == site);
                rows[first..first + count].iter().any(|row| predicate(row))
            }
        }
    }
}

#[derive(Clone, Copy)]
struct PhysicalSpan<'inputs> {
    instruction: &'inputs machine_code::FunctionFragmentInstructionSpan,
    start: usize,
    end: usize,
}

impl<'inputs> PhysicalSpan<'inputs> {
    fn new(
        instruction: &'inputs machine_code::FunctionFragmentInstructionSpan,
    ) -> Result<Self, Error> {
        let start = host(instruction.offset)?;
        let end = start
            .checked_add(instruction.bytes.len())
            .ok_or(Error::Overflow)?;
        Ok(Self {
            instruction,
            start,
            end,
        })
    }
}

struct PhysicalSpans<'inputs> {
    spans: Vec<PhysicalSpan<'inputs>>,
    zero_length_anchors: Vec<(u64, usize)>,
}

// Canonical physical spans let interval checks visit only overlapping bytes.
// An unordered fragment falls back to scanning its instructions.
impl<'inputs> PhysicalSpans<'inputs> {
    fn prepare(fragment: &'inputs FunctionFragment) -> Option<Self> {
        let estimated: usize = fragment
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum();
        let mut spans = Vec::with_capacity(estimated);
        let mut zero_length_anchors = Vec::new();
        let mut previous_end = 0;
        for instruction in fragment.instructions() {
            let span = PhysicalSpan::new(instruction).ok()?;
            if span.start < previous_end {
                return None;
            }
            previous_end = span.end;
            // Only empty instructions and conditional fallthroughs can own a
            // zero-byte row. Check the semantic owner at lookup time.
            if instruction.bytes.is_empty() {
                zero_length_anchors.push((instruction.offset, spans.len()));
            }
            if let Some(FunctionFragmentBranchEvidence::Conditional(branch)) =
                instruction.branch.as_deref()
            {
                zero_length_anchors.push((branch.when_fallthrough_offset, spans.len()));
            }
            spans.push(span);
        }
        if !zero_length_anchors.is_sorted() {
            zero_length_anchors.sort_unstable();
        }
        Some(Self {
            spans,
            zero_length_anchors,
        })
    }

    fn interval_is_exact(&self, row: &SemanticCodeAttribution) -> Result<bool, Error> {
        if row.byte_count == 0 {
            let offset = u64::try_from(row.code_offset).map_err(|_| Error::Overflow)?;
            let first = self
                .zero_length_anchors
                .partition_point(|&(anchor, _)| anchor < offset);
            return Ok(self.zero_length_anchors[first..]
                .iter()
                .take_while(|&&(anchor, _)| anchor == offset)
                .any(|(_, position)| {
                    supports(
                        self.spans[*position].instruction,
                        row.site,
                        row.code_offset,
                        0,
                    )
                }));
        }
        let end = row
            .code_offset
            .checked_add(row.byte_count)
            .ok_or(Error::Overflow)?;
        let range = overlap_range(&self.spans, row.code_offset, end, |span| {
            (span.start, span.end)
        });
        bytes_are_exact(row, end, self.spans[range].iter().copied().map(Ok))
    }
}

// Binary-searches sorted non-overlapping spans for `[start, end)` so `bytes_are_exact` visits
// only overlapping instructions rather than scanning the entire fragment.
fn overlap_range<T>(
    spans: &[T],
    start: usize,
    end: usize,
    bounds: impl Fn(&T) -> (usize, usize),
) -> std::ops::Range<usize> {
    let first = spans.partition_point(|span| bounds(span).1 <= start);
    let last = spans.partition_point(|span| bounds(span).0 < end);
    first..last
}

fn supports(
    instruction: &machine_code::FunctionFragmentInstructionSpan,
    site: SemanticCodeSite,
    offset: usize,
    length: usize,
) -> bool {
    let ordinary =
        u64::try_from(offset).ok() == Some(instruction.offset) && length == instruction.bytes.len();
    match site {
        SemanticCodeSite::Operation(operation) => {
            ordinary && instruction.provenance.operations.contains(&operation)
        }
        SemanticCodeSite::Edge(edge) => match &instruction.control {
            Control::OperationTrap { .. } => false,
            Control::EliminateEmpty { psi_edge }
            | Control::Crash { psi_edge, .. }
            | Control::PrivilegeExit { psi_edge } => ordinary && edge == *psi_edge,
            Control::HostedExitProcess { completion_edge } => edge == *completion_edge && ordinary,
            Control::Return { psi_return_edge }
            | Control::TailCall {
                psi_return_edge, ..
            } => ordinary && edge == *psi_return_edge,
            Control::Jump { successor } => {
                successor.role == SelectedSuccessorRole::Semantic
                    && ordinary
                    && Some(edge) == successor.psi_edge
            }
            Control::ConditionalBranch {
                when_taken,
                when_fallthrough,
                ..
            } => {
                (when_taken.role == SelectedSuccessorRole::Semantic
                    && ordinary
                    && Some(edge) == when_taken.psi_edge)
                    || (when_fallthrough.role == SelectedSuccessorRole::Semantic
                        && Some(edge) == when_fallthrough.psi_edge
                        && length == 0
                        && matches!(
                            instruction.branch.as_deref(),
                            Some(FunctionFragmentBranchEvidence::Conditional(branch)) if u64::try_from(offset).ok() == Some(branch.when_fallthrough_offset)
                        ))
            }
            Control::None => ordinary && instruction.provenance.edges.contains(&edge),
            Control::InternalCall { owner, .. } => ordinary && owner.edge() == Some(edge),
            Control::NormalizedForeignCall {
                invocation_site, ..
            } => {
                ordinary
                    && *invocation_site
                        == semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
            }
        },
    }
}

fn interval_is_exact(
    fragment: &FunctionFragment,
    row: &SemanticCodeAttribution,
) -> Result<bool, Error> {
    if row.byte_count == 0 {
        return Ok(fragment
            .instructions()
            .any(|instruction| supports(instruction, row.site, row.code_offset, 0)));
    }
    let end = row
        .code_offset
        .checked_add(row.byte_count)
        .ok_or(Error::Overflow)?;
    bytes_are_exact(row, end, fragment.instructions().map(PhysicalSpan::new))
}

fn bytes_are_exact<'a>(
    row: &SemanticCodeAttribution,
    end: usize,
    spans: impl Iterator<Item = Result<PhysicalSpan<'a>, Error>>,
) -> Result<bool, Error> {
    let mut minimum = usize::MAX;
    let mut maximum = 0;
    let mut covered = 0usize;
    for span in spans {
        let span = span?;
        // A marker may belong to another site without owning any of this row's bytes.
        if span.start == span.end || span.end <= row.code_offset || span.start >= end {
            continue;
        }
        let length = span.instruction.bytes.len();
        if !supports(span.instruction, row.site, span.start, length) {
            return Ok(false);
        }
        minimum = minimum.min(span.start);
        maximum = maximum.max(span.end);
        covered = covered.checked_add(length).ok_or(Error::Overflow)?;
    }
    Ok(minimum == row.code_offset && maximum == end && covered == row.byte_count)
}

#[cfg(test)]
mod interval_ranges;

#[cfg(test)]
mod tests;
