// Builds per-function `Domain` groups from split-requirement segments by
// stitching incoming block-edge connectors and intersecting candidate view sets.

use register_model::{RegisterClassId, RegisterViewId};
use selected_instructions::{SelectedBlockId, VirtualRegisterId};

use crate::FixedPrecoloredSegmentHomeError;
use register_homes::{
    FixedPrecoloredHomeDomainId, FixedPrecoloredSourceSegmentId,
    FixedPrecoloredSourceSegmentOpening, FunctionFixedPrecoloredSplitRequirements,
};
use selected_instructions::LiveRangePoint;

use crate::work_accounting::Work;

#[inline]
fn hash_block_id(block: SelectedBlockId) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, block.0)
}

#[derive(Default)]
struct BlockDomainTable {
    entries: arena::InlineProbeTable<(SelectedBlockId, usize)>, // Dense `(block, closing_domain_index)` pairs.
}

impl BlockDomainTable {
    fn clear(&mut self) {
        self.entries.clear_preserving_slots();
    }

    fn get(&self, block: SelectedBlockId) -> Option<usize> {
        let hash = hash_block_id(block);
        self.entries
            .get(hash, |&(existing, _)| existing == block)
            .map(|&(_, domain)| domain)
    }

    fn insert(&mut self, block: SelectedBlockId, domain: usize) {
        let hash = hash_block_id(block);
        let _ = self.entries.upsert(
            hash,
            |&(existing, _)| existing == block,
            |entry| entry.1 = domain,
            || (block, domain),
        );
    }
}

#[derive(Debug, Clone)]
pub(super) struct Segment {
    pub(super) id: FixedPrecoloredSourceSegmentId,
    pub(super) block: SelectedBlockId,
    pub(super) start: LiveRangePoint,
    pub(super) end: LiveRangePoint,
}

#[derive(Debug, Clone)]
pub(super) struct Domain {
    pub(super) id: FixedPrecoloredHomeDomainId,
    pub(super) virtual_register: VirtualRegisterId,
    pub(super) class: RegisterClassId,
    pub(super) segments: Vec<Segment>, // Non-empty once built; `first_point`/`first_segment` rely on this.
    pub(super) candidates: Vec<RegisterViewId>, // Non-empty, sorted ascending so `intersect` can binary-search.
}

impl Domain {
    pub(super) fn first_point(&self) -> LiveRangePoint {
        self.segments
            .iter()
            .map(|segment| segment.start)
            .min()
            .expect("domain owns a source segment")
    }

    pub(super) fn first_segment(&self) -> FixedPrecoloredSourceSegmentId {
        self.segments
            .iter()
            .map(|segment| segment.id)
            .min()
            .expect("domain owns a source segment")
    }
}

pub(super) fn build(
    function: usize,
    requirements: &FunctionFixedPrecoloredSplitRequirements,
    work: &mut Work,
) -> Result<Vec<Domain>, FixedPrecoloredSegmentHomeError> {
    work.rule_evaluations(1)?;
    work.validation_steps(1)?;
    work.iterations(1)?;
    let mut domains = Vec::<Domain>::new();
    let mut closing_by_block = BlockDomainTable::default();
    for register in &requirements.registers {
        work.rule_evaluations(1)?;
        work.validation_steps(1)?;
        work.iterations(1)?;
        closing_by_block.clear();
        for fragment in &register.fragments {
            let mut current = None;
            for segment in &fragment.segments {
                work.validation_steps(1)?;
                work.commits(1)?;
                work.iterations(1)?;
                let domain = match segment.opening {
                    FixedPrecoloredSourceSegmentOpening::SourceRangeStartV1 => new_domain(
                        function,
                        register.virtual_register,
                        register.class,
                        segment.candidates.clone(),
                        &mut domains,
                        work,
                    )?,
                    FixedPrecoloredSourceSegmentOpening::IncomingSourceEdgeV1 { connector } => {
                        let domain = closing_by_block.get(connector.source).ok_or(
                            FixedPrecoloredSegmentHomeError::MissingIncomingDomain {
                                function,
                                register: register.virtual_register.0,
                                block: connector.source.0,
                            },
                        )?;
                        intersect(
                            function,
                            register.virtual_register,
                            segment.id,
                            &mut domains[domain].candidates,
                            &segment.candidates,
                        )?;
                        domain
                    }
                    FixedPrecoloredSourceSegmentOpening::IncompatibleFixedUseDomainBoundaryV1 {
                        ..
                    } => new_domain(
                        function,
                        register.virtual_register,
                        register.class,
                        segment.candidates.clone(),
                        &mut domains,
                        work,
                    )?,
                };
                domains[domain].segments.push(Segment {
                    id: segment.id,
                    block: fragment.block,
                    start: segment.start,
                    end: segment.end,
                });
                current = Some(domain);
            }
            let current = current.ok_or(FixedPrecoloredSegmentHomeError::SegmentMismatch {
                function,
                register: register.virtual_register.0,
                segment: 0,
            })?;
            closing_by_block.insert(fragment.block, current);
        }
    }
    Ok(domains)
}

fn new_domain(
    function: usize,
    virtual_register: VirtualRegisterId,
    class: RegisterClassId,
    candidates: Vec<RegisterViewId>,
    domains: &mut Vec<Domain>,
    work: &mut Work,
) -> Result<usize, FixedPrecoloredSegmentHomeError> {
    let raw = u32::try_from(domains.len())
        .map_err(|_| FixedPrecoloredSegmentHomeError::DomainIdentityOverflow { function })?;
    if candidates.is_empty() {
        return Err(FixedPrecoloredSegmentHomeError::EmptyDomain {
            function,
            register: virtual_register.0,
            segment: 0,
        });
    }
    work.rule_evaluations(1)?;
    work.validation_steps(1)?;
    work.commits(1)?;
    work.iterations(1)?;
    domains.push(Domain {
        id: FixedPrecoloredHomeDomainId(raw),
        virtual_register,
        class,
        segments: Vec::new(),
        candidates,
    });
    Ok(domains.len() - 1)
}

fn intersect(
    function: usize,
    register: VirtualRegisterId,
    segment: FixedPrecoloredSourceSegmentId,
    current: &mut Vec<RegisterViewId>,
    incoming: &[RegisterViewId],
) -> Result<(), FixedPrecoloredSegmentHomeError> {
    if current.as_slice() != incoming {
        current.retain(|candidate| incoming.binary_search(candidate).is_ok());
    }
    if current.is_empty() {
        return Err(FixedPrecoloredSegmentHomeError::EmptyDomain {
            function,
            register: register.0,
            segment: segment.0,
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn block_domain_table_rehashes_overwrites_and_clears() {
        let mut table = BlockDomainTable::default();
        for step in (1u32..=36).rev() {
            let block = SelectedBlockId(step * 7);
            table.insert(block, step as usize);
            table.insert(block, step as usize + 100);
        }
        assert!(table.entries.is_promoted());
        for step in 1u32..=36 {
            assert_eq!(
                table.get(SelectedBlockId(step * 7)),
                Some(step as usize + 100)
            );
        }
        assert_eq!(table.get(SelectedBlockId(9999)), None);
        table.clear();
        assert_eq!(table.get(SelectedBlockId(7)), None);
        table.insert(SelectedBlockId(7), 42);
        assert_eq!(table.get(SelectedBlockId(7)), Some(42));
    }
}
