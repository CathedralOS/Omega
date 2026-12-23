// Re-exports operation-level structural place input queries for `unit_validation`.

mod structural_roots;
pub(crate) use structural_roots::visit_operation_place_inputs;
