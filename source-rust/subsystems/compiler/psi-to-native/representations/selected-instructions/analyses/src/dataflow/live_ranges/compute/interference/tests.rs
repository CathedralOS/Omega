use super::*;
use selected_instructions::{LiveRangePoint, VirtualRegisterId};

fn range(id: u32, fragments: Vec<LiveRangeFragment>) -> VirtualLiveRange {
    VirtualLiveRange {
        virtual_register: VirtualRegisterId(id),
        class: register_model::RegisterClassId(0),
        occurrences: Vec::new(),
        fixed_constraints: Vec::new(),
        fragments,
        edge_connectors: Vec::new(),
    }
}

fn expected(rows: &[VirtualLiveRange]) -> Vec<VirtualInterference> {
    let mut pairs = Vec::new();
    for (lower, left) in rows.iter().enumerate() {
        for right in rows.iter().skip(lower + 1) {
            if left.fragments.iter().any(|left| {
                left.start < left.end
                    && right.fragments.iter().any(|right| {
                        right.start < right.end
                            && left.block == right.block
                            && left.start < right.end
                            && right.start < left.end
                    })
            }) {
                pairs.push(VirtualInterference {
                    lower: left.virtual_register,
                    higher: right.virtual_register,
                });
            }
        }
    }
    pairs.sort_unstable();
    pairs.dedup();
    pairs
}

#[test]
fn sweep_matches_every_row_pair() {
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut next = |bound: u32| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % u64::from(bound)) as u32
    };
    for _ in 0..200 {
        let rows = (0..next(24) + 1)
            .map(|row| {
                let fragments = (0..next(5))
                    .map(|_| {
                        let start = next(40);
                        LiveRangeFragment {
                            block: SelectedBlockId(next(3) * 100_003),
                            start: LiveRangePoint(start),
                            end: LiveRangePoint(start + next(12)),
                        }
                    })
                    .collect::<Vec<_>>();
                range(row * 100_003, fragments)
            })
            .collect::<Vec<_>>();
        assert_eq!(
            interference(&rows).iter().collect::<Vec<_>>(),
            expected(&rows)
        );
        let mut dense_blocks = rows.clone();
        for row in &mut dense_blocks {
            for fragment in &mut row.fragments {
                fragment.block.0 %= 3;
            }
        }
        assert_eq!(
            interference(&dense_blocks).iter().collect::<Vec<_>>(),
            expected(&dense_blocks)
        );
        let reversed = rows.into_iter().rev().collect::<Vec<_>>();
        assert_eq!(
            interference(&reversed).iter().collect::<Vec<_>>(),
            expected(&reversed)
        );
    }
    let fragments = vec![
        LiveRangeFragment {
            block: SelectedBlockId(u32::MAX),
            start: LiveRangePoint(0),
            end: LiveRangePoint(10),
        };
        128
    ];
    let rows = vec![
        range(u32::MAX, fragments.clone()),
        range(0, fragments.clone()),
        range(u32::MAX, fragments),
        range(9, Vec::new()),
    ];
    assert_eq!(
        interference(&rows).iter().collect::<Vec<_>>(),
        expected(&rows)
    );
    assert!(interference(&[]).is_empty());
}
