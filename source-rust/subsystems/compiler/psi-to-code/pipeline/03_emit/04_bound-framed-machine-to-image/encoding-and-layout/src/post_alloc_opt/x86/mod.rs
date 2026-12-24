// x86-64 post-allocation decoding, peepholes, and VEX promotion.

pub(super) mod decode;
#[path = "peephole/peephole.rs"]
pub(super) mod peephole;
pub(super) mod vex_promote;
