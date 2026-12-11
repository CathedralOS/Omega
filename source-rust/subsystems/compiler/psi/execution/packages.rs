//! Per-value type witnesses are checking evidence. A package stores its
//! ordinary reference and callable fields. Each construction and opening
//! describes how their types relate at that operation.
use semantic_vocabulary::{MachineId, OperationId, StructuralFieldId, StructuralTypeId};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TerminalPackageCatalog {
    /// Ordered by the public record's structural type.
    pub schemas: Vec<TerminalPackageSchema>,
    /// A site names an opening by its zero-based index in this vector.
    pub openings: Vec<TerminalPackageOpening>,
    /// Ordered by (machine, operation), with at most one row per operation.
    pub sites: Vec<TerminalPackageSite>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalPackageSchema {
    pub record: StructuralTypeId,
    /// Abstract sized referents, in declaration order. The package fields
    /// can use these behind references and in callable signatures.
    pub witnesses: Vec<StructuralTypeId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalPackageOpening {
    pub machine: MachineId,
    pub record: StructuralTypeId,
    /// The projected package itself, before selecting one of its fields.
    pub subject: crate::StructuralArgument,
    /// Abstract types in binder order. Separate openings may share these
    /// identities when replay proves their observed values have a common copy origin.
    pub witnesses: Vec<StructuralTypeId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalPackageSite {
    pub machine: MachineId,
    pub operation: OperationId,
    pub event: TerminalPackageEvent,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalPackageEvent {
    /// EstablishRecord checks every initializer under these concrete types.
    Construct { witnesses: Vec<StructuralTypeId> },
    /// The field operand must come from the subject named by this opening.
    Project {
        opening: u32,
        field: StructuralFieldId,
    },
    /// The selected descriptor and its dependent arguments must have the
    /// abstract contract and types of the same opening.
    Invoke { opening: u32 },
    /// An existing field takes a value projected from the same live package.
    Store {
        opening: u32,
        field: StructuralFieldId,
    },
}

impl TerminalPackageCatalog {
    /// The abstract binders whose references must store any admitted witness.
    /// Concrete witness identities at construction do not change their own layouts.
    pub fn abstract_witnesses(&self) -> Vec<StructuralTypeId> {
        let capacity = self
            .schemas
            .iter()
            .map(|row| row.witnesses.len())
            .sum::<usize>()
            + self
                .openings
                .iter()
                .map(|row| row.witnesses.len())
                .sum::<usize>();
        let mut types = Vec::with_capacity(capacity);
        for row in &self.schemas {
            types.extend_from_slice(&row.witnesses);
        }
        for row in &self.openings {
            types.extend_from_slice(&row.witnesses);
        }
        if types.len() > 1 && !types.windows(2).all(|pair| pair[0] < pair[1]) {
            if !types.windows(2).all(|pair| pair[0] <= pair[1]) {
                types.sort_unstable();
            }
            types.dedup();
        }
        types
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn abstract_witnesses_deduplicates_and_preserves_sorted_fast_path() {
        let sorted_catalog = TerminalPackageCatalog {
            schemas: vec![TerminalPackageSchema {
                record: StructuralTypeId::new(1).unwrap(),
                witnesses: vec![
                    StructuralTypeId::new(2).unwrap(),
                    StructuralTypeId::new(4).unwrap(),
                ],
            }],
            openings: vec![TerminalPackageOpening {
                machine: MachineId::new(1).unwrap(),
                record: StructuralTypeId::new(1).unwrap(),
                subject: crate::StructuralArgument {
                    place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    access: crate::StructuralAccess::SharedBorrow,
                    path: Vec::new(),
                },
                witnesses: vec![StructuralTypeId::new(7).unwrap()],
            }],
            sites: Vec::new(),
        };
        assert_eq!(
            sorted_catalog.abstract_witnesses(),
            vec![
                StructuralTypeId::new(2).unwrap(),
                StructuralTypeId::new(4).unwrap(),
                StructuralTypeId::new(7).unwrap(),
            ]
        );

        let unsorted_catalog = TerminalPackageCatalog {
            schemas: vec![TerminalPackageSchema {
                record: StructuralTypeId::new(1).unwrap(),
                witnesses: vec![
                    StructuralTypeId::new(7).unwrap(),
                    StructuralTypeId::new(2).unwrap(),
                ],
            }],
            openings: vec![TerminalPackageOpening {
                machine: MachineId::new(1).unwrap(),
                record: StructuralTypeId::new(1).unwrap(),
                subject: crate::StructuralArgument {
                    place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    access: crate::StructuralAccess::SharedBorrow,
                    path: Vec::new(),
                },
                witnesses: vec![
                    StructuralTypeId::new(2).unwrap(),
                    StructuralTypeId::new(4).unwrap(),
                ],
            }],
            sites: Vec::new(),
        };
        assert_eq!(
            unsorted_catalog.abstract_witnesses(),
            vec![
                StructuralTypeId::new(2).unwrap(),
                StructuralTypeId::new(4).unwrap(),
                StructuralTypeId::new(7).unwrap(),
            ]
        );
    }
}
