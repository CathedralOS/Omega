// We compute the ownership facts that descriptor and reference flow graphs read
// from a function's current operations: whether a call's argument storage is
// closed (`call_accesses`) and which structural types can never retain a loan
// (`storage_regions`).

// Scope boundary: live ownership-frontier replay and address-range scalar
// ordering (`RangeRelations`) are intentionally excluded; they served only the
// retired native abstract-operations optimizer.

mod call_accesses;
pub(crate) use call_accesses::argument_storage_is_closed;
mod storage_regions;
pub(crate) use storage_regions::EstablishedLoanFreedom;
