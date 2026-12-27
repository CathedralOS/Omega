// Support module in `operations::storage` that validates runtime index selectors (<= 64-bit integers) and resolves primitive leaf scalar types along structural paths.

use semantic_vocabulary::{ScalarType, StructuralTypeId, ValueId};
use terminal_psi::StructuralPathSegment;
use terminal_semantics::descriptor_lifetimes::StructuralTypeIndex;

pub(crate) fn leaf_type(
    type_index: &StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    selector_type: impl Fn(ValueId) -> Option<ScalarType>,
) -> Option<ScalarType> {
    path.iter()
        .filter_map(StructuralPathSegment::runtime_index)
        .all(|(index, _)| runtime_selector(selector_type(index)))
        .then(|| terminal_semantics::primitive_projection_type(type_index, root, path))
        .flatten()
}

pub(crate) fn read_leaf_type(
    type_index: &StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    selector_type: impl Fn(ValueId) -> Option<ScalarType>,
) -> Option<ScalarType> {
    path.iter()
        .filter_map(StructuralPathSegment::runtime_index)
        .all(|(index, _)| runtime_selector(selector_type(index)))
        .then(|| terminal_semantics::primitive_read_projection_type(type_index, root, path))
        .flatten()
}

pub(crate) fn runtime_selector(selector: Option<ScalarType>) -> bool {
    matches!(selector, Some(ScalarType::Integer(integer)) if integer.bits().is_some_and(|bits| bits <= 64))
}
