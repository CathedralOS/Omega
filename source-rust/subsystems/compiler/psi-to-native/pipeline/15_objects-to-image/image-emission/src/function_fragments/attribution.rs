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
            Control::EliminateEmpty { psi_edge } | Control::Crash { psi_edge, .. } => {
                push(SemanticCodeSite::Edge(*psi_edge), offset, length)?
            }
            Control::HostedExitProcess { completion_edge } => {
                push(SemanticCodeSite::Edge(*completion_edge), offset, length)?;
            }
            Control::Return { psi_return_edge } => {
                push(SemanticCodeSite::Edge(*psi_return_edge), offset, length)?
            }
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
    rows.sort_by_key(|row| (row.operation_ordinal, row.code_offset, row.byte_count));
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
    Ok(joined)
}

pub(super) fn validate_current(
    fragment: &FunctionFragment,
    source: &target_vocabulary::NativeFunctionPublication,
    rows: &[SemanticCodeAttribution],
) -> Result<(), Error> {
    let physical = PhysicalSpans::prepare(fragment);
    let attributed = AttributionRows::new(rows);
    let mut previous_ends = std::collections::BTreeMap::new();
    for row in rows {
        if ordinal(source, row.site)? != row.operation_ordinal
            || previous_ends
                .get(&row.site)
                .is_some_and(|end| *end >= row.code_offset)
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
        previous_ends.insert(
            row.site,
            row.code_offset
                .checked_add(row.byte_count)
                .ok_or(Error::Overflow)?,
        );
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
            Control::EliminateEmpty { psi_edge } | Control::Crash { psi_edge, .. } => {
                vec![*psi_edge]
            }
            Control::HostedExitProcess { completion_edge } => vec![*completion_edge],
            Control::Return { psi_return_edge } => vec![*psi_return_edge],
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
        rows.sort_by_key(|row| row.site);
        Self { rows }
    }

    fn at(&self, site: SemanticCodeSite) -> &[&'inputs SemanticCodeAttribution] {
        let first = self.rows.partition_point(|row| row.site < site);
        let count = self.rows[first..].partition_point(|row| row.site == site);
        &self.rows[first..first + count]
    }
}

struct PhysicalSpan<'inputs> {
    instruction: &'inputs machine_code::FunctionFragmentInstructionSpan,
    start: usize,
    end: usize,
}

struct PhysicalSpans<'inputs> {
    spans: Vec<PhysicalSpan<'inputs>>,
    zero_length_anchors: Vec<(u64, usize)>,
}

// Canonical physical spans let interval checks visit only overlapping bytes.
// Other input shapes retain the original full scan and its error order.
impl<'inputs> PhysicalSpans<'inputs> {
    fn prepare(fragment: &'inputs FunctionFragment) -> Option<Self> {
        let mut spans = Vec::new();
        let mut zero_length_anchors = Vec::new();
        let mut previous_end = 0;
        for instruction in fragment.instructions() {
            let start = host(instruction.offset).ok()?;
            let end = start.checked_add(instruction.bytes.len())?;
            if start < previous_end {
                return None;
            }
            previous_end = end;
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
            spans.push(PhysicalSpan {
                instruction,
                start,
                end,
            });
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
        let mut minimum = usize::MAX;
        let mut maximum = 0;
        let mut covered = 0usize;
        let mut found = false;
        for span in &self.spans[range] {
            if !supports(
                span.instruction,
                row.site,
                span.start,
                span.instruction.bytes.len(),
            ) {
                return Ok(false);
            }
            found = true;
            minimum = minimum.min(span.start);
            maximum = maximum.max(span.end);
            covered = covered
                .checked_add(span.instruction.bytes.len())
                .ok_or(Error::Overflow)?;
        }
        Ok(found && minimum == row.code_offset && maximum == end && covered == row.byte_count)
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
            Control::EliminateEmpty { psi_edge } | Control::Crash { psi_edge, .. } => {
                ordinary && edge == *psi_edge
            }
            Control::HostedExitProcess { completion_edge } => edge == *completion_edge && ordinary,
            Control::Return { psi_return_edge } => ordinary && edge == *psi_return_edge,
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
    if row.byte_count == 0
        && fragment
            .instructions()
            .any(|instruction| supports(instruction, row.site, row.code_offset, 0))
    {
        return Ok(true);
    }
    let end = row
        .code_offset
        .checked_add(row.byte_count)
        .ok_or(Error::Overflow)?;
    let mut minimum = usize::MAX;
    let mut maximum = 0usize;
    let mut covered = 0usize;
    let mut found = false;
    for instruction in fragment.instructions() {
        let start = host(instruction.offset)?;
        let instruction_end = start
            .checked_add(instruction.bytes.len())
            .ok_or(Error::Overflow)?;
        if supports(instruction, row.site, start, instruction.bytes.len()) {
            if (instruction_end <= row.code_offset || start >= end)
                && (!instruction.bytes.is_empty() || start != row.code_offset || end != start)
            {
                continue;
            }
            found = true;
            minimum = minimum.min(start);
            maximum = maximum.max(instruction_end);
            covered = covered
                .checked_add(instruction.bytes.len())
                .ok_or(Error::Overflow)?;
        } else if (start < end && instruction_end > row.code_offset)
            || (instruction.bytes.is_empty() && start > row.code_offset && start < end)
        {
            return Ok(false);
        }
    }
    Ok(found && minimum == row.code_offset && maximum == end && covered == row.byte_count)
}

#[cfg(test)]
mod interval_ranges {
    use super::overlap_range;

    #[test]
    fn ordered_interval_ranges_match_direct_membership() {
        let spans = [
            (0usize, 0usize),
            (0, 2),
            (2, 2),
            (2, 2),
            (4, 7),
            (7, 7),
            (9, 10),
        ];
        for start in 0..=11 {
            for end in start + 1..=12 {
                let expected: Vec<_> = spans
                    .iter()
                    .enumerate()
                    .filter(|(_, (span_start, span_end))| *span_end > start && *span_start < end)
                    .map(|(position, _)| position)
                    .collect();
                let actual: Vec<_> = overlap_range(&spans, start, end, |span| *span).collect();
                assert_eq!(actual, expected, "range {start}..{end}");
            }
        }
        assert_eq!(
            overlap_range(&[] as &[(usize, usize)], 1, 2, |span| *span),
            0..0
        );
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Control, FunctionFragment, SelectedSuccessorRole, SemanticCodeAttribution,
        SemanticCodeSite, produce_current as produce, validate_current as validate,
    };
    use machine_code::{FunctionFragmentBlockSpan, FunctionFragmentInstructionSpan};
    use selected_instructions::{
        MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId, SelectedInstructionId,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId};
    use target_vocabulary::NativeFunctionPublication;

    #[test]
    fn attribution_requires_the_published_ordinal_and_complete_interval() {
        let (fragment, mut source) = fixture();
        let operation = OperationId::new(2).unwrap();
        let rows = produce(&fragment, &source).unwrap();
        validate(&fragment, &source, &rows).unwrap();
        let position = rows
            .iter()
            .position(|row| row.site == SemanticCodeSite::Operation(operation))
            .unwrap();
        assert_eq!(
            (
                rows[position].operation_ordinal,
                rows[position].code_offset,
                rows[position].byte_count
            ),
            (1, 5, 2)
        );
        for corruption in 0..4 {
            let mut changed = rows.clone();
            match corruption {
                0 => {
                    changed.remove(position);
                }
                1 => changed[position].byte_count -= 1,
                2 => {
                    changed[position].code_offset -= 1;
                    changed[position].byte_count += 1;
                }
                3 => changed[position].operation_ordinal = 0,
                _ => unreachable!(),
            }
            assert!(
                validate(&fragment, &source, &changed).is_err(),
                "attribution corruption {corruption}"
            );
        }
        source
            .sites
            .retain(|(site, _)| *site != SemanticCodeSite::Operation(operation));
        assert!(produce(&fragment, &source).is_err());
        assert!(validate(&fragment, &source, &rows).is_err());
    }

    fn fixture() -> (FunctionFragment, NativeFunctionPublication) {
        let first = OperationId::new(1).unwrap();
        let second = OperationId::new(2).unwrap();
        let edge = EdgeId::new(3).unwrap();
        let source = NativeFunctionPublication {
            machine: MachineId::new(1).unwrap(),
            operation_count: 3,
            sites: vec![
                (first.into(), 0),
                (second.into(), 1),
                (SemanticCodeSite::Edge(edge), 2),
            ],
            byte_literals: Vec::new(),
            call_targets: Vec::new(),
        };
        let mut instructions = Vec::new();
        for (index, (offset, length, operation)) in [
            (0, 2, Some(first)),
            (2, 3, Some(first)),
            (5, 2, Some(second)),
            (7, 1, None),
        ]
        .into_iter()
        .enumerate()
        {
            instructions.push(FunctionFragmentInstructionSpan {
                instruction: SelectedInstructionId(index as u32),
                alternative: MachineAlternativeKey {
                    family: MachineAlternativeFamily::MaterializeI64,
                    variant: 0,
                },
                offset,
                bytes: vec![0x90; length],
                branch: None,
                internal_machine_fixup: None,
                normalized_foreign_call_fixup: None,
                image_address_fixup: None,
                provenance: selected_instructions::SelectedInstructionProvenance {
                    operations: operation.into_iter().collect(),
                    ..Default::default()
                },
                control: if operation.is_some() {
                    Control::None
                } else {
                    Control::Return {
                        psi_return_edge: edge,
                    }
                },
            });
        }
        let fragment = FunctionFragment {
            machine: source.machine,
            attachment: None,
            provenance: Default::default(),
            byte_count: 8,
            bytes: vec![0x90; 8],
            blocks: vec![FunctionFragmentBlockSpan {
                block: SelectedBlockId(0),
                offset: 0,
                byte_count: 8,
                instructions,
            }],
        };
        (fragment, source)
    }

    #[test]
    fn process_exit_completion_edge_owns_its_terminal_span() {
        let (mut fragment, source) = fixture();
        let terminal = fragment.blocks[0].instructions.last_mut().unwrap();
        let Control::Return { psi_return_edge } = &terminal.control else {
            panic!("return fixture");
        };
        let psi_return_edge = *psi_return_edge;
        terminal.control = Control::HostedExitProcess {
            completion_edge: psi_return_edge,
        };
        let start = usize::try_from(terminal.offset).unwrap();
        let byte_count = terminal.bytes.len();
        let rows = produce(&fragment, &source).unwrap();
        validate(&fragment, &source, &rows).unwrap();
        let position = rows
            .iter()
            .position(|row| row.site == SemanticCodeSite::Edge(psi_return_edge))
            .unwrap();
        assert_eq!(rows[position].code_offset, start);
        assert_eq!(rows[position].byte_count, byte_count);
        let mut changed = rows.clone();
        changed[position].byte_count = 0;
        assert!(validate(&fragment, &source, &changed).is_err());
        let mut changed = rows;
        changed[position].code_offset += 1;
        assert!(validate(&fragment, &source, &changed).is_err());
    }

    #[test]
    fn contiguous_spans_coalesce_without_absorbing_neighboring_operations() {
        let (fragment, source) = fixture();
        let rows = produce(&fragment, &source).unwrap();
        assert_eq!(rows.len(), 3);
        assert_eq!((rows[0].code_offset, rows[0].byte_count), (0, 5));
        validate(&fragment, &source, &rows).unwrap();

        let mut extended = rows.clone();
        extended[0].byte_count = 7;
        assert!(validate(&fragment, &source, &extended).is_err());
        let mut shifted = rows.clone();
        shifted[1].code_offset -= 1;
        shifted[1].byte_count += 1;
        assert!(validate(&fragment, &source, &shifted).is_err());
    }

    #[test]
    fn omitted_operation_and_return_attribution_reject() {
        let (fragment, source) = fixture();
        let rows = produce(&fragment, &source).unwrap();
        for removed in 0..rows.len() {
            let mut omitted = rows.clone();
            omitted.remove(removed);
            assert!(validate(&fragment, &source, &omitted).is_err());
        }
    }

    #[test]
    fn branch_edges_share_an_ordinal_and_keep_their_own_byte_ranges() {
        use machine_code::{
            FunctionFragmentBranchEvidence, FunctionFragmentConditionalBranchEvidence,
            FunctionFragmentConditionalBranchPredicate, FunctionFragmentSuccessorProvenance,
        };

        let (mut fragment, mut source) = fixture();
        let taken = EdgeId::new(3).unwrap();
        let fallthrough = EdgeId::new(4).unwrap();
        source.sites.push((SemanticCodeSite::Edge(fallthrough), 2));
        let successor = |edge, block| {
            Box::new(FunctionFragmentSuccessorProvenance {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(edge),
                block: SelectedBlockId(block),
                source_target: BlockId::new(block as u64).unwrap(),
                bindings: Vec::new(),
                work: Vec::new(),
            })
        };
        let branch = fragment.blocks[0].instructions.last_mut().unwrap();
        let predicate = FunctionFragmentConditionalBranchPredicate::NonZeroV1;
        branch.control = Control::ConditionalBranch {
            predicate,
            when_taken: successor(taken, 1),
            when_fallthrough: successor(fallthrough, 2),
        };
        branch.branch = Some(Box::new(FunctionFragmentBranchEvidence::Conditional(
            FunctionFragmentConditionalBranchEvidence {
                predicate,
                source_block: SelectedBlockId(0),
                when_taken_edge: Some(taken),
                when_taken_block: SelectedBlockId(1),
                when_taken_offset: 0,
                when_fallthrough_edge: Some(fallthrough),
                when_fallthrough_block: SelectedBlockId(2),
                when_fallthrough_offset: 8,
                byte_displacement: -8,
                decoded_register_reads: Vec::new(),
                decoded_effects: selected_instructions::MachineEncodedEffects::fallthrough_v1(
                    Vec::new(),
                    Vec::new(),
                ),
            },
        )));
        let mut rows = produce(&fragment, &source).unwrap();
        validate(&fragment, &source, &rows).unwrap();
        let expected = [(taken, 7, 1), (fallthrough, 8, 0)];
        for (row, (edge, offset, count)) in rows[2..].iter().zip(expected) {
            assert_eq!(
                *row,
                SemanticCodeAttribution {
                    site: SemanticCodeSite::Edge(edge),
                    operation_ordinal: 2,
                    code_offset: offset,
                    byte_count: count,
                }
            );
        }
        rows.last_mut().unwrap().code_offset = 9;
        assert!(validate(&fragment, &source, &rows).is_err());
    }

    #[test]
    fn bridge_continuation_does_not_attribute_the_semantic_edge_twice() {
        let (mut fragment, mut source) = fixture();
        let edge = EdgeId::new(4).unwrap();
        source
            .sites
            .push((SemanticCodeSite::Edge(edge), source.operation_count));
        source.operation_count += 1;
        let successor = machine_code::FunctionFragmentSuccessorProvenance {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(edge),
            block: SelectedBlockId(1),
            source_target: BlockId::new(2).unwrap(),
            bindings: Vec::new(),
            work: Vec::new(),
        };
        let mut jump = fragment.blocks[0].instructions[3].clone();
        jump.instruction = SelectedInstructionId(4);
        jump.offset = 8;
        jump.control = Control::Jump {
            successor: Box::new(successor.clone()),
        };
        fragment.blocks[0].instructions.push(jump.clone());
        jump.instruction = SelectedInstructionId(5);
        jump.offset = 9;
        jump.control = Control::Jump {
            successor: Box::new(machine_code::FunctionFragmentSuccessorProvenance {
                role: SelectedSuccessorRole::EdgeTransferContinuation,
                block: SelectedBlockId(2),
                ..successor
            }),
        };
        fragment.blocks[0].instructions.push(jump);
        fragment.blocks[0].byte_count = 10;
        fragment.byte_count = 10;
        fragment.bytes.resize(10, 0x90);
        let rows = produce(&fragment, &source).unwrap();
        validate(&fragment, &source, &rows).unwrap();
        let row = rows
            .iter()
            .find(|row| row.site == SemanticCodeSite::Edge(edge))
            .unwrap();
        assert_eq!((row.code_offset, row.byte_count), (8, 1));
        let mut forged = rows.clone();
        let row = forged
            .iter_mut()
            .find(|row| row.site == SemanticCodeSite::Edge(edge))
            .unwrap();
        row.byte_count = 2;
        assert!(validate(&fragment, &source, &forged).is_err());
        let row = forged
            .iter_mut()
            .find(|row| row.site == SemanticCodeSite::Edge(edge))
            .unwrap();
        row.code_offset = 9;
        row.byte_count = 1;
        assert!(validate(&fragment, &source, &forged).is_err());
    }

    #[test]
    fn disjoint_same_site_spans_are_not_widened_over_another_operation() {
        let (mut fragment, source) = fixture();
        let instructions = &mut fragment.blocks[0].instructions;
        instructions[1].provenance.operations = vec![OperationId::new(2).unwrap()];
        instructions[2].provenance.operations = vec![OperationId::new(1).unwrap()];
        let rows = produce(&fragment, &source).unwrap();
        validate(&fragment, &source, &rows).unwrap();
        assert_eq!(rows.len(), 4);
        assert_eq!((rows[0].code_offset, rows[0].byte_count), (0, 2));
        assert_eq!((rows[1].code_offset, rows[1].byte_count), (5, 2));
        let forged = vec![
            SemanticCodeAttribution {
                site: SemanticCodeSite::Operation(OperationId::new(1).unwrap()),
                operation_ordinal: 0,
                code_offset: 0,
                byte_count: 7,
            },
            SemanticCodeAttribution {
                site: SemanticCodeSite::Operation(OperationId::new(2).unwrap()),
                operation_ordinal: 1,
                code_offset: 2,
                byte_count: 3,
            },
            SemanticCodeAttribution {
                site: SemanticCodeSite::Edge(EdgeId::new(3).unwrap()),
                operation_ordinal: 2,
                code_offset: 7,
                byte_count: 1,
            },
        ];
        assert!(validate(&fragment, &source, &forged).is_err());
    }

    #[test]
    fn operation_trap_attributes_only_its_owning_occurrence() {
        let (mut fragment, source) = fixture();
        let expected = produce(&fragment, &source).unwrap();
        let operation = fragment.blocks[0].instructions[0].provenance.operations[0];
        fragment.blocks[0].instructions[0].control = Control::OperationTrap { operation };
        let actual = produce(&fragment, &source).unwrap();
        assert_eq!(actual, expected);
        validate(&fragment, &source, &actual).unwrap();
        fragment.blocks[0].instructions[0].control = Control::OperationTrap {
            operation: OperationId::new(99).unwrap(),
        };
        assert!(produce(&fragment, &source).is_err());
        assert!(validate(&fragment, &source, &actual).is_err());
        fragment.blocks[0].instructions[0].control = Control::OperationTrap { operation };
        fragment.blocks[0].instructions[0]
            .provenance
            .edges
            .push(EdgeId::new(1).unwrap());
        assert!(produce(&fragment, &source).is_err());
        assert!(validate(&fragment, &source, &actual).is_err());
    }

    #[test]
    fn internal_jump_attributes_its_operation_not_a_fabricated_edge() {
        let (mut fragment, source) = fixture();
        let expected = produce(&fragment, &source).unwrap();
        let operation = fragment.blocks[0].instructions[0].provenance.operations[0];
        let successor = machine_code::FunctionFragmentSuccessorProvenance {
            role: SelectedSuccessorRole::OperationContinuation { operation },
            psi_edge: None,
            block: SelectedBlockId(1),
            source_target: BlockId::new(1).unwrap(),
            bindings: Vec::new(),
            work: Vec::new(),
        };
        fragment.blocks[0].instructions[0].control = Control::Jump {
            successor: Box::new(successor.clone()),
        };
        let actual = produce(&fragment, &source).unwrap();
        assert_eq!(actual, expected);
        validate(&fragment, &source, &actual).unwrap();
        for forged in [
            machine_code::FunctionFragmentSuccessorProvenance {
                psi_edge: EdgeId::new(1),
                ..successor.clone()
            },
            machine_code::FunctionFragmentSuccessorProvenance {
                role: SelectedSuccessorRole::OperationContinuation {
                    operation: OperationId::new(99).unwrap(),
                },
                ..successor
            },
        ] {
            fragment.blocks[0].instructions[0].control = Control::Jump {
                successor: Box::new(forged),
            };
            assert!(produce(&fragment, &source).is_err());
            assert!(validate(&fragment, &source, &actual).is_err());
        }
    }

    #[test]
    fn compiler_spill_gaps_remain_unattributed_and_every_site_interval_is_required() {
        let (mut fragment, source) = fixture();
        let instructions = &mut fragment.blocks[0].instructions;
        instructions[1].provenance = Default::default();
        instructions[2].provenance.operations = vec![OperationId::new(1).unwrap()];
        let rows = produce(&fragment, &source).unwrap();
        validate(&fragment, &source, &rows).unwrap();
        assert_eq!(rows.len(), 3);
        assert_eq!((rows[0].code_offset, rows[0].byte_count), (0, 2));
        assert_eq!((rows[1].code_offset, rows[1].byte_count), (5, 2));
        for missing in [0, 1] {
            let mut omitted = rows.clone();
            omitted.remove(missing);
            assert!(validate(&fragment, &source, &omitted).is_err());
        }
        let mut widened = rows.clone();
        widened[0].byte_count = 7;
        widened.remove(1);
        assert!(validate(&fragment, &source, &widened).is_err());
        let mut duplicate = rows.clone();
        duplicate.insert(1, rows[0]);
        assert!(validate(&fragment, &source, &duplicate).is_err());
        let mut reordered = rows.clone();
        reordered.swap(0, 1);
        assert!(validate(&fragment, &source, &reordered).is_err());
        let mut shifted = rows.clone();
        shifted[1].code_offset += 1;
        shifted[1].byte_count -= 1;
        assert!(validate(&fragment, &source, &shifted).is_err());
    }

    #[test]
    fn contiguous_membership_cannot_be_forged_as_nonmaximal_intervals() {
        let (fragment, source) = fixture();
        let mut rows = produce(&fragment, &source).unwrap();
        let mut second = rows[0];
        rows[0].byte_count = 2;
        second.code_offset = 2;
        second.byte_count = 3;
        rows.insert(1, second);
        assert!(validate(&fragment, &source, &rows).is_err());
    }
}
