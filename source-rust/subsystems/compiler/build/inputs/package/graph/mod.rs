//! Package graph construction, source-root disjointness, and dependency closure.

pub(in crate::package) mod construction;
pub(in crate::package) mod dependency_graph;

pub(crate) fn clear_compatible_nested_cache() {
    construction::clear_compatible_nested_cache();
}
