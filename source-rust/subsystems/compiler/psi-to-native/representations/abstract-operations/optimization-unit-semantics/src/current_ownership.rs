/*
The ownership facts the descriptor and reference graphs read from a function's
current operations: whether a call's argument storage is closed, which storage
cannot retain a loan, and the dominators of each reachable block. Live
ownership-frontier replay and the address-range scalar ordering
(`RangeRelations`) used to live here as well; they served only the native
abstract-operations optimizer. The replay is archived with it, at this file's
path under `_recycling/`; the ordering is in git history.
*/

mod call_accesses;
pub(crate) use call_accesses::argument_storage_is_closed;
mod storage_regions;
