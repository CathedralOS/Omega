//! Checks by-value storage dependencies without following borrowed referents.
//!
//! Artifact and native validators share this graph so records, case payloads and
//! arrays have one containment rule. Sparse semantic identities are mapped onto
//! sorted declaration rows. Iterative traversal keeps artifact depth off the
//! Rust stack and sizes cycle detection to the number of declarations.

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralTypeDeclaration, StructuralTypeShape};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StorageGraphError {
    MissingType(StructuralTypeId),
    DuplicateType(StructuralTypeId),
    Cycle(StructuralTypeId),
}

/// Borrows the declarations used by both cycle and attachment-storage checks.
pub struct StorageTypeGraph<'types> {
    rows: Vec<&'types StructuralTypeDeclaration>,
    dense: bool,
}

impl<'types> StorageTypeGraph<'types> {
    pub fn new(
        declarations: impl IntoIterator<Item = &'types StructuralTypeDeclaration>,
    ) -> Result<Self, StorageGraphError> {
        let mut rows: Vec<_> = declarations.into_iter().collect();
        if !rows.windows(2).all(|pair| pair[0].id <= pair[1].id) {
            rows.sort_unstable_by_key(|declaration| declaration.id);
        }
        let mut dense = true;
        for (position, row) in rows.iter().enumerate() {
            if position > 0 && rows[position - 1].id == row.id {
                return Err(StorageGraphError::DuplicateType(row.id));
            }
            if row.id.get() != (position as u64) + 1 {
                dense = false;
            }
        }
        Ok(Self { rows, dense })
    }

    #[inline]
    fn row(&self, identity: StructuralTypeId) -> Result<usize, StorageGraphError> {
        if self.dense {
            if let Some(slot) = usize::try_from(identity.get())
                .ok()
                .and_then(|raw| raw.checked_sub(1))
                && slot < self.rows.len()
            {
                return Ok(slot);
            }
            return Err(StorageGraphError::MissingType(identity));
        }
        self.rows
            .binary_search_by_key(&identity, |declaration| declaration.id)
            .map_err(|_| StorageGraphError::MissingType(identity))
    }

    /// Returns sorted identities of the storage owned by the supplied roots.
    /// References and element views do not make their referents owned storage.
    pub fn storage_reachable_from(
        &self,
        roots: impl IntoIterator<Item = StructuralTypeId>,
    ) -> Result<Vec<StructuralTypeId>, StorageGraphError> {
        let mut storage = Vec::new();
        self.reachability().visit(roots, |declaration| {
            storage.push(declaration.id);
        })?;
        if storage.len() > 1 && !storage.is_sorted() {
            storage.sort_unstable();
        }
        Ok(storage)
    }

    pub fn reachability(&self) -> StorageReachability<'_, 'types> {
        StorageReachability {
            graph: self,
            visited: vec![false; self.rows.len()],
        }
    }

    /// Returns the roots and every declaration that owns their storage.
    #[cfg(test)]
    pub(crate) fn storage_dependents(
        &self,
        roots: impl IntoIterator<Item = StructuralTypeId>,
    ) -> Result<Vec<StructuralTypeId>, StorageGraphError> {
        let n = self.rows.len();
        let mut in_degree = vec![0usize; n];
        let mut total_edges = 0usize;
        for declaration in &self.rows {
            for_each_owned_child(&declaration.shape, |child| {
                in_degree[self.row(child)?] += 1;
                total_edges += 1;
                Ok(())
            })?;
        }
        let mut offsets = Vec::with_capacity(n + 1);
        let mut cursor = Vec::with_capacity(n);
        let mut running = 0usize;
        for &deg in &in_degree {
            offsets.push(running);
            cursor.push(running);
            running += deg;
        }
        offsets.push(running);
        let mut callers = vec![0usize; total_edges];
        for (row, declaration) in self.rows.iter().enumerate() {
            for_each_owned_child(&declaration.shape, |child| {
                let child_row = self.row(child)?;
                let slot = cursor[child_row];
                callers[slot] = row;
                cursor[child_row] = slot + 1;
                Ok(())
            })?;
        }
        let mut pending = roots
            .into_iter()
            .map(|id| self.row(id))
            .collect::<Result<Vec<_>, _>>()?;
        let mut visited = vec![false; n];
        while let Some(row) = pending.pop() {
            if !std::mem::replace(&mut visited[row], true) {
                pending.extend_from_slice(&callers[offsets[row]..offsets[row + 1]]);
            }
        }
        Ok(self
            .rows
            .iter()
            .zip(visited)
            .filter_map(|(declaration, visited)| visited.then_some(declaration.id))
            .collect())
    }

    /// Rejects missing by-value children and cycles, including zero-length arrays.
    pub fn validate_acyclic(&self) -> Result<(), StorageGraphError> {
        #[derive(Clone, Copy)]
        enum Visit {
            Unseen,
            Active {
                parent: usize,
                children: OwnedChildCursor,
            },
            Complete,
        }

        // Suspend each parent at its next field. Even a record with many
        // repeated children needs only one entry in the declaration table.
        let mut visits = vec![Visit::Unseen; self.rows.len()];
        for root in 0..self.rows.len() {
            if matches!(visits[root], Visit::Complete) {
                continue;
            }
            // Completing the root resumes at its own completed row and
            // ends the walk without reserving a sentinel row.
            let mut row = root;
            visits[root] = Visit::Active {
                parent: root,
                children: OwnedChildCursor::default(),
            };
            while let Visit::Active { parent, children } = &mut visits[row] {
                let Some(child) = children.next(&self.rows[row].shape) else {
                    let finished = row;
                    row = *parent;
                    visits[finished] = Visit::Complete;
                    continue;
                };
                let child_row = self.row(child)?;
                match visits[child_row] {
                    Visit::Complete => continue,
                    Visit::Active { .. } => return Err(StorageGraphError::Cycle(child)),
                    Visit::Unseen => {
                        visits[child_row] = Visit::Active {
                            parent: row,
                            children: OwnedChildCursor::default(),
                        };
                        row = child_row;
                    }
                }
            }
        }
        Ok(())
    }
}

/// Visits each owned-storage declaration once across successive root sets.
pub struct StorageReachability<'graph, 'types> {
    graph: &'graph StorageTypeGraph<'types>,
    visited: Vec<bool>,
}

impl StorageReachability<'_, '_> {
    pub fn visit(
        &mut self,
        roots: impl IntoIterator<Item = StructuralTypeId>,
        mut visit: impl FnMut(&StructuralTypeDeclaration),
    ) -> Result<(), StorageGraphError> {
        let mut pending: Vec<_> = roots.into_iter().collect();
        while let Some(identity) = pending.pop() {
            let row = self.graph.row(identity)?;
            if std::mem::replace(&mut self.visited[row], true) {
                continue;
            }
            let declaration = self.graph.rows[row];
            visit(declaration);
            for_each_owned_child(&declaration.shape, |child| {
                pending.push(child);
                Ok(())
            })?;
        }
        Ok(())
    }
}

/// Group zero holds direct fields. Later groups are case payloads in
/// declaration order. References and element views have no owned children.
#[derive(Clone, Copy, Default)]
struct OwnedChildCursor {
    group: usize,
    field: usize,
}

impl OwnedChildCursor {
    fn next(&mut self, shape: &StructuralTypeShape) -> Option<StructuralTypeId> {
        match shape {
            StructuralTypeShape::FixedArray { element, .. } => {
                if self.field != 0 {
                    return None;
                }
                self.field = 1;
                return Some(*element);
            }
            StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {}
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::TypeParameter
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ElementView { .. } => return None,
        }
        loop {
            let fields = if self.group == 0 {
                shape.direct_fields().unwrap_or_default()
            } else {
                &shape.cases().get(self.group - 1)?.fields
            };
            while let Some(field) = fields.get(self.field) {
                self.field += 1;
                if let Some(child) = field.field_type.as_structural() {
                    return Some(child);
                }
            }
            self.group += 1;
            self.field = 0;
        }
    }
}

fn for_each_owned_child(
    shape: &StructuralTypeShape,
    mut visit: impl FnMut(StructuralTypeId) -> Result<(), StorageGraphError>,
) -> Result<(), StorageGraphError> {
    let mut children = OwnedChildCursor::default();
    while let Some(child) = children.next(shape) {
        visit(child)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::ScalarType;
    use terminal_psi::{ArrayExtent, TerminalIdentityIndex};

    fn id(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }

    fn declaration(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: id(raw),
            identity: TerminalIdentityIndex(1),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape,
        }
    }

    fn array(raw: u64, element: u64) -> StructuralTypeDeclaration {
        declaration(
            raw,
            StructuralTypeShape::FixedArray {
                element: id(element),
                length: ArrayExtent::Literal(1),
            },
        )
    }

    #[test]
    fn sparse_shared_children_are_not_cycles_and_roots_limit_storage() {
        let rows = [
            array(900, 20),
            declaration(
                20,
                StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
            ),
            array(10, 20),
        ];
        let graph = StorageTypeGraph::new(&rows).unwrap();
        assert_eq!(graph.validate_acyclic(), Ok(()));
        assert_eq!(
            graph.storage_reachable_from([id(10)]),
            Ok(vec![id(10), id(20)])
        );
        assert_eq!(
            graph.storage_reachable_from([id(999)]),
            Err(StorageGraphError::MissingType(id(999)))
        );
        assert_eq!(
            graph.storage_dependents([id(20)]),
            Ok(vec![id(10), id(20), id(900)])
        );
    }

    #[test]
    fn borrowed_element_view_does_not_own_its_element() {
        let rows = [declaration(
            1,
            StructuralTypeShape::ElementView {
                element: id(1),
                access: None,
            },
        )];
        let graph = StorageTypeGraph::new(&rows).unwrap();
        assert_eq!(graph.validate_acyclic(), Ok(()));
        assert_eq!(graph.storage_reachable_from([id(1)]), Ok(vec![id(1)]));
    }

    fn owned_field(ordinal: u32, child: u64) -> terminal_psi::StructuralFieldDeclaration {
        terminal_psi::StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: semantic_vocabulary::StructuralFieldId::new(u64::from(ordinal)).unwrap(),
            identity: TerminalIdentityIndex(ordinal),
            relevance: terminal_psi::BindingRelevance::Relevant,
            field_type: terminal_psi::StructuralFieldType::Structural(id(child)),
            storage: None,
        }
    }

    #[test]
    fn records_and_case_payloads_share_the_owned_storage_rule() {
        use semantic_vocabulary::StructuralCaseId;
        use terminal_psi::{StructuralAccess, StructuralCaseDeclaration, StructuralRecordStorage};
        let field = |child| owned_field(1, child);
        let case = |child| StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: StructuralCaseId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            fields: vec![field(child)],
        };
        let mut rows = [
            declaration(
                1,
                StructuralTypeShape::Record {
                    fields: vec![field(2)],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            declaration(
                2,
                StructuralTypeShape::Sum {
                    cases: vec![case(3)],
                },
            ),
            declaration(
                3,
                StructuralTypeShape::Mixed {
                    fields: vec![field(4)],
                    cases: vec![case(5)],
                },
            ),
            declaration(4, StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean)),
            declaration(
                5,
                StructuralTypeShape::Reference {
                    referent: id(1),
                    access: StructuralAccess::SharedBorrow,
                },
            ),
        ];
        let graph = StorageTypeGraph::new(&rows).unwrap();
        assert_eq!(graph.validate_acyclic(), Ok(()));
        assert_eq!(
            graph.storage_reachable_from([id(1)]),
            Ok((1..=5).map(id).collect())
        );
        assert_eq!(
            graph.storage_dependents([id(4)]),
            Ok((1..=4).map(id).collect())
        );
        rows[4] = array(5, 1);
        assert_eq!(
            StorageTypeGraph::new(&rows).unwrap().validate_acyclic(),
            Err(StorageGraphError::Cycle(id(1)))
        );
    }

    #[test]
    fn missing_children_and_duplicate_identities_reject() {
        let rows = [array(1, 2)];
        assert_eq!(
            StorageTypeGraph::new(&rows).unwrap().validate_acyclic(),
            Err(StorageGraphError::MissingType(id(2)))
        );
        let rows = [array(1, 2), array(1, 3)];
        assert!(
            matches!(StorageTypeGraph::new(&rows), Err(StorageGraphError::DuplicateType(identity)) if identity == id(1))
        );
    }

    #[test]
    fn first_field_of_a_wide_record_controls_the_diagnostic() {
        let check = |first, second| {
            let fields = (1..=256)
                .map(|ordinal| {
                    owned_field(
                        ordinal,
                        match ordinal {
                            1 => first,
                            2 => second,
                            _ => 20,
                        },
                    )
                })
                .collect();
            let rows = [
                declaration(
                    10,
                    StructuralTypeShape::Record {
                        fields,
                        storage: terminal_psi::StructuralRecordStorage::Packed,
                    },
                ),
                declaration(
                    20,
                    StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
                ),
            ];
            StorageTypeGraph::new(&rows).unwrap().validate_acyclic()
        };
        assert_eq!(check(20, 20), Ok(()));
        assert_eq!(check(10, 20), Err(StorageGraphError::Cycle(id(10))));
        assert_eq!(check(999, 10), Err(StorageGraphError::MissingType(id(999))));
    }

    #[test]
    fn deep_graphs_and_zero_length_cycles_are_checked_iteratively() {
        let mut rows: Vec<_> = (1..4096).map(|raw| array(raw, raw + 1)).collect();
        rows.push(declaration(
            4096,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
        ));
        assert_eq!(
            StorageTypeGraph::new(&rows).unwrap().validate_acyclic(),
            Ok(())
        );
        rows[4095].shape = StructuralTypeShape::FixedArray {
            element: id(1),
            length: ArrayExtent::Literal(0),
        };
        assert_eq!(
            StorageTypeGraph::new(&rows).unwrap().validate_acyclic(),
            Err(StorageGraphError::Cycle(id(1)))
        );
    }
}
