// Re-exports `seal_copies` for sealing `MaterializedFixedViewCopies` with its custody receipt.

pub(crate) mod seal;
pub(crate) use seal::seal_copies;
