#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ReferenceOriginExtent {
    Projected,
    WithinRegion,
}
