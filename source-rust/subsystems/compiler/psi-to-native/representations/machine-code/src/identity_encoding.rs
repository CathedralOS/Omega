//! Shared domain-digest encoders for register views, register units, and resolved branch arms.

use register_model::{RegisterUnitId, RegisterViewId};
use wire::digest_encoder;

pub(crate) fn encode_views(
    hasher: &mut digest_encoder::DomainDigestEncoder,
    views: &[RegisterViewId],
) {
    hasher.u64(views.len() as u64);
    for view in views {
        hasher.raw(&view.0.to_le_bytes());
    }
}

pub(crate) fn encode_units(
    hasher: &mut digest_encoder::DomainDigestEncoder,
    units: &[RegisterUnitId],
) {
    hasher.u64(units.len() as u64);
    for unit in units {
        hasher.raw(&unit.0.to_le_bytes());
    }
}

pub(crate) fn encode_conditional_branch_arm(
    hasher: &mut digest_encoder::DomainDigestEncoder,
    branch: &crate::ResolvedConditionalBranchEvidence,
) {
    hasher.byte(1);
    hasher.byte(branch.predicate.rank());
    hasher.raw(&branch.source_block.0.to_le_bytes());
    hasher.raw(
        &branch
            .when_taken_edge
            .map_or(0, |edge| edge.get())
            .to_le_bytes(),
    );
    hasher.raw(&branch.when_taken_block.0.to_le_bytes());
    hasher.raw(&branch.when_taken_offset.to_le_bytes());
    hasher.raw(
        &branch
            .when_fallthrough_edge
            .map_or(0, |edge| edge.get())
            .to_le_bytes(),
    );
    hasher.raw(&branch.when_fallthrough_block.0.to_le_bytes());
    hasher.raw(&branch.when_fallthrough_offset.to_le_bytes());
    hasher.raw(&branch.byte_displacement.to_le_bytes());
}

pub(crate) fn encode_jump_arm(
    hasher: &mut digest_encoder::DomainDigestEncoder,
    jump: &crate::ResolvedJumpEvidence,
) {
    hasher.byte(2);
    hasher.raw(&jump.source_block.0.to_le_bytes());
    hasher.raw(&jump.target_edge.map_or(0, |edge| edge.get()).to_le_bytes());
    hasher.raw(&jump.target_block.0.to_le_bytes());
    hasher.raw(&jump.target_offset.to_le_bytes());
    hasher.raw(&jump.byte_displacement.to_le_bytes());
}
