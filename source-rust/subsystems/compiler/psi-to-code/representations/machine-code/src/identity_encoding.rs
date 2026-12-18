// Shared domain-digest encoders for register views, register units, and resolved branch arms.

use register_model::{RegisterUnitId, RegisterViewId};
use wire::digest_encoder;

pub(crate) fn encode_views<Sink: selected_instructions::MachineIdentityBytes + ?Sized>(
    hasher: &mut Sink,
    views: &[RegisterViewId],
) {
    hasher.identity_bytes(&(views.len() as u64).to_le_bytes());
    for view in views {
        hasher.identity_bytes(&view.0.to_le_bytes());
    }
}

pub(crate) fn encode_units<Sink: selected_instructions::MachineIdentityBytes + ?Sized>(
    hasher: &mut Sink,
    units: &[RegisterUnitId],
) {
    hasher.identity_bytes(&(units.len() as u64).to_le_bytes());
    for unit in units {
        hasher.identity_bytes(&unit.0.to_le_bytes());
    }
}

// Discriminant byte `1` separates conditional branches from `0` (no branch) and `2` (jump)
// in `relaxation_identity::encode_functions`. `EdgeId` is non-zero, so `0` unambiguously
// encodes an absent Psi edge.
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

// Discriminant byte `2` separates unconditional jumps from `0` (no branch) and `1` (conditional).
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
