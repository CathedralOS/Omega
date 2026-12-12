use crate::FixedPrecoloredSplitRequirementError;
use register_homes::{VirtualLegalitySpan, VirtualRegisterAllocationLegality};
use selected_instructions::{LiveRangeEdgeConnector, LiveRangeFragment, VirtualLiveRange};

pub(super) struct FragmentInput<'a> {
    pub(super) fragment: &'a LiveRangeFragment,
    pub(super) spans: &'a [VirtualLegalitySpan],
    pub(super) incoming: Option<LiveRangeEdgeConnector>,
}

pub(super) fn tree<'a>(
    function: usize,
    range: &'a VirtualLiveRange,
    legality: &'a VirtualRegisterAllocationLegality,
) -> Result<Vec<FragmentInput<'a>>, FixedPrecoloredSplitRequirementError> {
    let register = range.virtual_register.0;
    if range.fragments.is_empty() {
        return Err(
            FixedPrecoloredSplitRequirementError::MissingSourceFragment { function, register },
        );
    }
    let mut connectors: Vec<_> = range
        .edge_connectors
        .iter()
        .map(|connector| (connector.target, Some(*connector)))
        .collect();
    if connectors.len() > 1 {
        connectors.sort_unstable_by_key(|&(target, _)| target);
        if connectors.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(
                FixedPrecoloredSplitRequirementError::UnsupportedCrossBlockRange {
                    function,
                    register,
                },
            );
        }
    }

    let mut span_offset = 0usize;
    let mut admitted = Vec::with_capacity(range.fragments.len());
    let mut inputs = Vec::with_capacity(range.fragments.len());
    for fragment in &range.fragments {
        if fragment.start > fragment.end {
            return Err(FixedPrecoloredSplitRequirementError::IntervalOverflow {
                function,
                register,
            });
        }
        let first_span = span_offset;
        let mut expected = fragment.start;
        while expected < fragment.end {
            let span = legality
                .spans
                .get(span_offset)
                .filter(|span| {
                    span.block == fragment.block
                        && span.start == expected
                        && span.start < span.end
                        && span.end <= fragment.end
                })
                .ok_or(
                    FixedPrecoloredSplitRequirementError::NonCanonicalPointDomain {
                        function,
                        register,
                        point: expected.0,
                    },
                )?;
            expected = span.end;
            span_offset += 1;
        }
        let spans = &legality.spans[first_span..span_offset];
        let incoming = connectors
            .binary_search_by_key(&fragment.block, |&(target, _)| target)
            .ok()
            .and_then(|pos| connectors[pos].1.take());
        match incoming {
            Some(connector) if admitted.binary_search(&connector.source).is_ok() => {
                inputs.push(FragmentInput {
                    fragment,
                    spans,
                    incoming: Some(connector),
                });
            }
            None => {
                inputs.push(FragmentInput {
                    fragment,
                    spans,
                    incoming: None,
                });
            }
            _ => {
                return Err(
                    FixedPrecoloredSplitRequirementError::UnsupportedCrossBlockRange {
                        function,
                        register,
                    },
                );
            }
        }
        if let Some(&last_block) = admitted.last() {
            match last_block.cmp(&fragment.block) {
                std::cmp::Ordering::Less => admitted.push(fragment.block),
                std::cmp::Ordering::Equal => {}
                std::cmp::Ordering::Greater => {
                    if let Err(pos) = admitted.binary_search(&fragment.block) {
                        admitted.insert(pos, fragment.block);
                    }
                }
            }
        } else {
            admitted.push(fragment.block);
        }
    }
    if span_offset != legality.spans.len() {
        return Err(
            FixedPrecoloredSplitRequirementError::UnsupportedCrossBlockRange { function, register },
        );
    }
    Ok(inputs)
}
