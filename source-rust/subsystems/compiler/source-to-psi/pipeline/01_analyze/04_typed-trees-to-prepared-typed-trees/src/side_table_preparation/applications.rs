use super::*;
use typed_trees::side_table::TypePool;

// The product owns its type rows. Queries on a borrowed build prefix
// cannot extend that prefix or publish new IDs into it.
pub(super) enum TypeRows<'a> {
    Frozen(&'a TypedSideTable),
    Product(&'a mut TypedSideTable),
}

impl TypeRows<'_> {
    pub(super) fn table(&self) -> &TypedSideTable {
        match self {
            Self::Frozen(table) => table,
            Self::Product(table) => table,
        }
    }

    pub(super) fn publish(&mut self, worklist: &mut SpecializationWorklist) {
        if let Self::Product(table) = self
            && let Some(batch) = worklist.applications.take()
        {
            let pool = &mut table.type_pool;
            for row in &batch.types.rows[batch.first..] {
                let arguments = batch.types.arguments_slice(row.data_second, row.data_third);
                let expected = TypeId::from_zero_based(pool.rows.len());
                let actual = pool.intern_generic_instance(row.data_first, arguments);
                assert_eq!(
                    actual, expected,
                    "specialization changed a reserved type ID"
                );
            }
        }
    }
}

// Only the serial commit may reserve a row. Reuse the type interner's
// full owner-and-arguments key within the wave. Children reserve first,
// so every argument is already published when its parent is appended.
pub(super) struct NewApplications {
    types: TypePool,
    first: usize,
}

impl NewApplications {
    fn new() -> Self {
        let types = TypePool::new();
        Self {
            first: types.rows.len(),
            types,
        }
    }
}

impl CallTable<'_> {
    pub(super) fn reserve_application(
        &mut self,
        pool: &TypePool,
        owner: u32,
        arguments: &[u32],
    ) -> Option<TypeId> {
        match self {
            Self::Frozen { blocked, .. } => {
                *blocked = true;
                None
            }
            Self::Commit(_, worklist) if worklist.extend_types => {
                let batch = worklist
                    .applications
                    .get_or_insert_with(NewApplications::new);
                let local = batch.types.intern_generic_instance(owner, arguments);
                let offset = local.zero_based_index() - batch.first;
                Some(TypeId::from_zero_based(pool.rows.len() + offset))
            }
            Self::Commit(..) => None,
        }
    }
}
