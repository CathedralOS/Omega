// Unit tests for `fragment_comparison`: verifies hull coverage across private spill gaps and rejection of invalid coordinates or foreign semantic sites.

use super::{MachineId, ObjectCodeAttribution, OperationId, SemanticCodeSite, comparison_interval};

fn row(offset: usize, length: usize) -> ObjectCodeAttribution {
    ObjectCodeAttribution {
        machine: MachineId::new(1).unwrap(),
        attribution: machine_code::SemanticCodeAttribution {
            site: SemanticCodeSite::Operation(OperationId::new(2).unwrap()),
            operation_ordinal: 3,
            code_offset: offset,
            byte_count: length,
        },
        text_offset: 100 + offset,
    }
}

fn check(rows: &[ObjectCodeAttribution]) -> Result<(usize, usize), &'static str> {
    comparison_interval(
        MachineId::new(1).unwrap(),
        OperationId::new(2).unwrap(),
        3,
        100,
        64,
        rows,
    )
}

#[test]
fn comparison_child_covers_all_intervals_and_private_spill_gaps() {
    assert_eq!(check(&[row(8, 12)]), Ok((8, 12)));
    assert_eq!(check(&[row(8, 12), row(24, 16)]), Ok((8, 32)));
    assert_eq!(check(&[row(8, 12), row(20, 16)]), Ok((8, 28)));
}

#[test]
fn comparison_child_rejects_hostile_coordinates_and_foreign_sites() {
    assert!(check(&[]).is_err());
    for mutation in 0..8 {
        let mut rows = vec![row(8, 12), row(24, 16)];
        match mutation {
            0 => rows[0].attribution.operation_ordinal += 1,
            1 => rows[0].text_offset += 1,
            2 => rows[0].attribution.byte_count = 0,
            3 => rows[1] = row(16, 16),
            4 => rows[1] = row(60, 16),
            5 => rows.swap(0, 1),
            6 => rows[1].attribution.code_offset = usize::MAX,
            _ => rows
                .iter_mut()
                .for_each(|row| row.machine = MachineId::new(9).unwrap()),
        }
        assert!(check(&rows).is_err(), "coordinate mutation {mutation}");
    }
    for (site, width) in [
        (SemanticCodeSite::Operation(OperationId::new(7).unwrap()), 4),
        (
            SemanticCodeSite::Edge(semantic_vocabulary::EdgeId::new(7).unwrap()),
            0,
        ),
    ] {
        let mut foreign = row(21, width);
        foreign.attribution.site = site;
        assert!(check(&[row(8, 12), row(24, 16), foreign]).is_err());
    }
}
