// Distinguishes whether a reference origin stays within a projected sub-place
// or spans an enclosing storage region.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ReferenceOriginExtent {
    Projected,
    WithinRegion,
}
