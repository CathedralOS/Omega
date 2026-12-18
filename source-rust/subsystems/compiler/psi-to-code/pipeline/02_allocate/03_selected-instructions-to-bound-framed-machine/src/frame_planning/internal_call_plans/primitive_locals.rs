// We verify that a borrowed primitive scalar local passed to an internal call was
// established by an exact `FrameAddress` + `Store` pair in the selected function
// and resolve its committed stack-frame byte offset.
//
// `establishment.rs` checks the producer declaration, local slot geometry, and
// same-block instruction/provenance chain; `frame_location.rs` checks the call
// argument shape and maps the local slot to its `StructuralSourceLocation::Stack`
// offset.

mod establishment;

mod frame_location;

pub(super) use frame_location::location;
