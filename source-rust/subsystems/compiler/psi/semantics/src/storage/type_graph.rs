// Support module for `storage`: builds a sorted by-value ownership graph over
// `StructuralTypeDeclaration` rows to reject cycles and compute owned-storage
// reachability iteratively without following borrowed references.

use arena::{IdSet, NumericId};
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
    rows: Vec<&'types StructuralTypeDeclaration>, // Sorted ascending by `declaration.id` with no duplicates.
    dense: bool, // True when `rows[i].id == i + 1`, enabling O(1) index lookup instead of binary search.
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
        let mut reached = self.reachability();
        reached.visit(roots, |_| {})?;
        // Rows are sorted by identity, and the bitset yields ascending rows.
        let mut storage = Vec::with_capacity(reached.visited.len());
        storage.extend(reached.visited.iter().map(|row| self.rows[row.0].id));
        Ok(storage)
    }

    pub fn reachability(&self) -> StorageReachability<'_, 'types> {
        StorageReachability {
            graph: self,
            visited: IdSet::new(),
            pending_roots: Vec::new(),
            path: Vec::new(),
        }
    }

    /// Returns the roots and every declaration that owns their storage.
    #[cfg(test)]
    pub(crate) fn storage_dependents(
        &self,
        roots: impl IntoIterator<Item = StructuralTypeId>,
    ) -> Result<Vec<StructuralTypeId>, StorageGraphError> {
        let row_count = self.rows.len();
        let mut in_degree = vec![0usize; row_count];
        let mut total_edges = 0usize;
        for declaration in &self.rows {
            for_each_owned_child(&declaration.shape, |child| {
                in_degree[self.row(child)?] += 1;
                total_edges += 1;
                Ok(())
            })?;
        }
        let mut offsets = Vec::with_capacity(row_count + 1);
        let mut cursor = Vec::with_capacity(row_count);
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
        let mut visited = vec![false; row_count];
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
                let Some(child) = children.next(&self.rows[row].shape, ChildOrder::Declaration)
                else {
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

// Bit positions are dense, zero-based catalog rows even when semantic
// identities are sparse.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct TypeRow(usize);

impl NumericId for TypeRow {
    fn new(raw: u64) -> Option<Self> {
        usize::try_from(raw).ok().map(Self)
    }

    fn get(self) -> u64 {
        self.0 as u64
    }
}

/// Visits each owned-storage declaration once across successive root sets.
pub struct StorageReachability<'graph, 'types> {
    graph: &'graph StorageTypeGraph<'types>,
    visited: IdSet<TypeRow>, // Dense 0-based row indices already visited across all `visit` calls.
    pending_roots: Vec<StructuralTypeId>, // Reusable scratch buffer for reversing multi-root iterators.
    path: Vec<(usize, OwnedChildCursor)>, // Explicit DFS stack storing only branch points that still have earlier fields.
}

impl StorageReachability<'_, '_> {
    pub fn visit(
        &mut self,
        roots: impl IntoIterator<Item = StructuralTypeId>,
        mut visit: impl FnMut(&StructuralTypeDeclaration),
    ) -> Result<(), StorageGraphError> {
        // Preserve reverse order for arbitrary iterators. Keeping the first
        // root inline avoids a root buffer allocation for singleton queries.
        let mut roots = roots.into_iter();
        let Some(first) = roots.next() else {
            return Ok(());
        };
        self.pending_roots.clear();
        self.pending_roots.extend(roots);
        self.path.clear();
        for root in self.pending_roots.drain(..).rev().chain([first]) {
            let mut row = self.graph.row(root)?;
            if !self.visited.insert(TypeRow(row)) {
                continue;
            }
            visit(self.graph.rows[row]);
            let mut children = OwnedChildCursor::default();
            loop {
                let shape = &self.graph.rows[row].shape;
                let Some(child) = children.next(shape, ChildOrder::Reverse) else {
                    let Some(parent) = self.path.pop() else { break };
                    (row, children) = parent;
                    continue;
                };
                let child_row = self.graph.row(child)?;
                if !self.visited.insert(TypeRow(child_row)) {
                    continue;
                }
                // Only branch points need a saved cursor. A chain of fixed
                // arrays can run entirely in the current frame.
                if children.has_earlier_fields(shape) {
                    self.path.push((row, children));
                }
                row = child_row;
                children = OwnedChildCursor::default();
                visit(self.graph.rows[row]);
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum ChildOrder {
    Declaration,
    Reverse,
}

/// Count groups and fields from the chosen end. In declaration order,
/// direct fields precede case payloads. References own no referent storage.
#[derive(Clone, Copy, Default)]
struct OwnedChildCursor {
    group: usize, // 0 = direct fields, 1..=cases.len() = case payloads (reversed when `ChildOrder::Reverse`).
    field: usize, // Next field offset within the active group (or 0/1 for FixedArray).
}

impl OwnedChildCursor {
    fn has_earlier_fields(&self, shape: &StructuralTypeShape) -> bool {
        self.group < shape.cases().len()
            || self.field < shape.direct_fields().unwrap_or_default().len()
    }

    fn next(&mut self, shape: &StructuralTypeShape, order: ChildOrder) -> Option<StructuralTypeId> {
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
        let cases = shape.cases();
        while self.group <= cases.len() {
            let group = match order {
                ChildOrder::Declaration => self.group,
                ChildOrder::Reverse => cases.len() - self.group,
            };
            let fields = if group == 0 {
                shape.direct_fields().unwrap_or_default()
            } else {
                &cases[group - 1].fields
            };
            while self.field < fields.len() {
                let index = match order {
                    ChildOrder::Declaration => self.field,
                    ChildOrder::Reverse => fields.len() - 1 - self.field,
                };
                self.field += 1;
                if let Some(child) = fields[index].field_type.as_structural() {
                    return Some(child);
                }
            }
            self.group += 1;
            self.field = 0;
        }
        None
    }
}

#[cfg(test)]
fn for_each_owned_child(
    shape: &StructuralTypeShape,
    mut visit: impl FnMut(StructuralTypeId) -> Result<(), StorageGraphError>,
) -> Result<(), StorageGraphError> {
    let mut children = OwnedChildCursor::default();
    while let Some(child) = children.next(shape, ChildOrder::Declaration) {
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
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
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
            declaration(
                4,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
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
    fn wide_storage_with_pending_roots_visits_the_last_child_first() {
        let record = |last| {
            declaration(
                10,
                StructuralTypeShape::Record {
                    fields: (1..=256)
                        .map(|ordinal| owned_field(ordinal, if ordinal == 256 { last } else { 20 }))
                        .collect(),
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
            )
        };
        let mut rows = [
            record(900),
            array(20, 10),
            declaration(
                900,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
        ];
        let graph = StorageTypeGraph::new(&rows).unwrap();
        let roots = [id(20), id(10)];
        let mut reached = graph.reachability();
        let mut order = Vec::new();
        reached.visit(roots, |row| order.push(row.id)).unwrap();
        reached.visit([id(10)], |row| order.push(row.id)).unwrap();
        assert_eq!(order, [id(10), id(900), id(20)]);
        assert_eq!(
            graph.storage_reachable_from(roots),
            Ok(vec![id(10), id(20), id(900)])
        );

        rows[0] = record(999);
        let graph = StorageTypeGraph::new(&rows).unwrap();
        assert_eq!(
            graph.storage_reachable_from([id(888), id(10)]),
            Err(StorageGraphError::MissingType(id(999)))
        );
    }

    #[test]
    fn reachability_visits_case_payloads_before_direct_fields() {
        let rows = [
            declaration(
                1,
                StructuralTypeShape::Mixed {
                    fields: vec![owned_field(1, 2), owned_field(2, 3)],
                    cases: (1..=2)
                        .map(|ordinal| terminal_psi::StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: semantic_vocabulary::StructuralCaseId::new(ordinal).unwrap(),
                            identity: TerminalIdentityIndex(ordinal as u32),
                            fields: vec![owned_field(1, 3 + ordinal)],
                        })
                        .collect(),
                },
            ),
            array(2, 2),
            array(3, 3),
            array(4, 4),
            array(5, 5),
        ];
        let graph = StorageTypeGraph::new(&rows).unwrap();
        let mut order = Vec::new();
        graph
            .reachability()
            .visit([id(1)], |row| order.push(row.id))
            .unwrap();
        assert_eq!(order, [id(1), id(5), id(4), id(3), id(2)]);
    }

    #[test]
    fn sparse_reachability_keeps_sorted_identities_across_bitset_words() {
        let rows: Vec<_> = (1..=130)
            .rev()
            .map(|ordinal| array(ordinal * 1000, 1000))
            .collect();
        let graph = StorageTypeGraph::new(&rows).unwrap();
        assert_eq!(
            graph.storage_reachable_from([id(130000), id(65000), id(64000), id(65000)]),
            Ok(vec![id(1000), id(64000), id(65000), id(130000)])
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
                    StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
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
            StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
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
