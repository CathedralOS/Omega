// Specialized post-promotion peephole and CFG cleanup passes (packed register fusion, compare-zero branch fusion, x86 TBL splitting, split store-to-load forwarding, constant-branch folding, redundant extension elimination, and AArch64 128-bit frame-transfer pairing) re-exported through `cleanup.rs`.

use super::cleanup::*;
use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

mod compare_and_branches;
mod packed_and_tbl;
mod split_store_forward;
mod widths_and_rotates;

#[cfg(test)]
pub(crate) use compare_and_branches::fold_constant_branches;
pub(super) use compare_and_branches::fuse_compare_zero_branches;
pub(crate) use compare_and_branches::{ConstBranchScratch, fold_constant_branches_with_scratch};
pub(super) use packed_and_tbl::{
    elide_x86_mul_high_round_scale_clamp, fuse_packed_reg_ops,
    pair_aarch64_packed_128_frame_transfers, published_byte_literal, split_x86_tbl_u8x16,
};
#[cfg(test)]
pub(super) use split_store_forward::forward_split_store32_to_load64;
pub(super) use split_store_forward::{SplitStoreScratch, SplitStoreTarget};
#[cfg(test)]
pub(super) use widths_and_rotates::fold_known_widths;
pub(super) use widths_and_rotates::{
    WidthFoldScratch, eliminate_redundant_extensions, fold_known_widths_with_scratch,
    fold_width_blocks_with_scratch, fuse_rotate_right_in_place,
};

#[cfg(test)]
mod tests;
