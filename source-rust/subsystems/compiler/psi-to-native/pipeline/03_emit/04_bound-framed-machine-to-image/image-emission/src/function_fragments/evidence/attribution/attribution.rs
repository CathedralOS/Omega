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
        _ => false,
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
    let mut rows = Vec::new();
    for instruction in fragment.instructions() {
        let offset = host(instruction.offset)?;
        let length = instruction.bytes.len();
        let mut push = |site, code_offset, byte_count| -> Result<(), Error> {
            rows.push(SemanticCodeAttribution {
                site,
                operation_ordinal: ordinal(source, site)?,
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
    rows.sort_unstable_by_key(|row| {
        (
            row.operation_ordinal,
            row.site,
            row.code_offset,
            row.byte_count,
        )
    });
    rows.dedup();
    let mut joined: Vec<SemanticCodeAttribution> = Vec::new();
    for row in rows {
        if let Some(previous) = joined
            .last_mut()
            .filter(|previous| previous.site == row.site)
        {
            let end = previous
                .code_offset
                .checked_add(previous.byte_count)
                .ok_or(Error::Overflow)?;
            if row.code_offset > end {
                joined.push(row);
                continue;
            }
            if row.code_offset < end {
                return Err(Error::Mismatch("semantic physical intervals overlap"));
            }
            previous.byte_count = previous
                .byte_count
                .checked_add(row.byte_count)
                .ok_or(Error::Overflow)?;
        } else {
            joined.push(row);
        }
    }
    joined.sort_unstable_by_key(|row| (row.operation_ordinal, row.code_offset, row.byte_count));
    Ok(joined)
}

pub(super) fn validate_current(
    fragment: &FunctionFragment,
    source: &target_vocabulary::NativeFunctionPublication,
    rows: &[SemanticCodeAttribution],
) -> Result<(), Error> {
    let physical = PhysicalSpans::prepare(fragment);
    let attributed = AttributionRows::new(rows);
    let mut previous_ends: Vec<(SemanticCodeSite, usize)> = Vec::new();
    for row in rows {
        let prev_end = if let Some(&(site, end)) = previous_ends.last()
            && site == row.site
        {
            Some(end)
        } else {
            previous_ends
                .binary_search_by_key(&row.site, |(site, _)| *site)
                .ok()
                .map(|index| previous_ends[index].1)
        };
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
        if let Some((site, stored_end)) = previous_ends.last_mut()
            && *site == row.site
        {
            *stored_end = end;
        } else if previous_ends
            .last()
            .is_none_or(|(site, _)| *site < row.site)
        {
            previous_ends.push((row.site, end));
        } else {
            match previous_ends.binary_search_by_key(&row.site, |(site, _)| *site) {
                Ok(index) => previous_ends[index].1 = end,
                Err(index) => previous_ends.insert(index, (row.site, end)),
            }
        }
    }
    if !strictly_increasing(rows, |row| (row.operation_ordinal, row.code_offset)) {
        return Err(Error::Mismatch(
            "object semantic attribution order is not canonical",
        ));
    }
    for instruction in fragment.instructions() {
        let present = |site, offset, length| {
            attributed.at(site).iter().any(|row| {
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
        let edges: Vec<_> = match &instruction.control {
            Control::OperationTrap { operation } => {
                if instruction.provenance.operations.as_slice() != [*operation]
                    || !instruction.provenance.edges.is_empty()
                    || !instruction.provenance.work.is_empty()
                {
                    return Err(Error::Mismatch(
                        "operation trap changed its owning occurrence",
                    ));
                }
                Vec::new()
            }
            Control::EliminateEmpty { psi_edge }
            | Control::Crash { psi_edge, .. }
            | Control::PrivilegeExit { psi_edge } => {
                vec![*psi_edge]
            }
            Control::HostedExitProcess { completion_edge } => vec![*completion_edge],
            Control::Return { psi_return_edge }
            | Control::TailCall {
                psi_return_edge, ..
            } => vec![*psi_return_edge],
            Control::Jump { successor } => {
                if successor.role == SelectedSuccessorRole::Semantic {
                    vec![semantic_edge(successor)?]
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
                    Vec::new()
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
                [when_taken.as_ref(), when_fallthrough.as_ref()]
                    .into_iter()
                    .filter(|successor| successor.role == SelectedSuccessorRole::Semantic)
                    .map(semantic_edge)
                    .collect::<Result<Vec<_>, _>>()?
            }
            Control::InternalCall { owner, .. } => owner.edge().into_iter().collect(),
            Control::NormalizedForeignCall {
                invocation_site, ..
            } => match invocation_site {
                semantic_vocabulary::InvocationSite::InvokeNoNormal(_)
                | semantic_vocabulary::InvocationSite::Cleanup { .. } => {
                    return Err(Error::Mismatch(
                        "foreign invocation names a module invocation edge",
                    ));
                }
                semantic_vocabulary::InvocationSite::Operation(_) => Vec::new(),
                semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => {
                    vec![*edge]
                }
            },
            Control::None => instruction.provenance.edges.clone(),
        };
        let instruction_offset = host(instruction.offset)?;
        let instruction_end = instruction_offset
            .checked_add(instruction.bytes.len())
            .ok_or(Error::Overflow)?;
        for edge in edges {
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
                continue;
            }
            if !attributed
                .at(SemanticCodeSite::Edge(edge))
                .iter()
                .any(|row| {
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
                })
            {
                return Err(Error::Mismatch("object omits an attributed control edge"));
            }
        }
    }
    Ok(())
}

struct AttributionRows<'inputs> {
    rows: Vec<&'inputs SemanticCodeAttribution>,
}

impl<'inputs> AttributionRows<'inputs> {
    fn new(rows: &'inputs [SemanticCodeAttribution]) -> Self {
        let mut rows: Vec<_> = rows.iter().collect();
        rows.sort_unstable_by_key(|row| row.site);
        Self { rows }
    }

    fn at(&self, site: SemanticCodeSite) -> &[&'inputs SemanticCodeAttribution] {
        let first = self.rows.partition_point(|row| row.site < site);
        let count = self.rows[first..].partition_point(|row| row.site == site);
        &self.rows[first..first + count]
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
        let mut spans = Vec::new();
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
        zero_length_anchors.sort_unstable();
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
