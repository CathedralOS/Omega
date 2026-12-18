// Private capability token gating construction of published object records.
//
// Only stage 14 (`object-file`) depends on this crate and can pass
// `OBJECT_PUBLISHER` to `::issue(...)` constructors in `published-object`.
// Keeping the zero-sized `ObjectPublisher(())` in its own tiny crate lets
// `published-object` expose read-only accessors to stage 15 (`image-emission`
// and `native-artifact`) while making downstream forgery a compile-time error.

#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct ObjectPublisher(()); // Private unit field prevents external construction even if re-exported.

pub const OBJECT_PUBLISHER: ObjectPublisher = ObjectPublisher(());
