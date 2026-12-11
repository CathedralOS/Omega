//! Commit an authored equation to stable domain and field names. The terminal row
//! carries its own module coordinates and report fingerprint for replay.
use super::{
    Commitment, DomainDigestEncoder, Hash, Signature, TerminalIdentityTableBuilder, TypedTrees,
};
use crate::body::ProjectedContent;

pub(super) fn commit(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    signature: &Signature,
    identities: &mut TerminalIdentityTableBuilder,
    commitment: &mut Commitment,
) -> Result<(), &'static str> {
    if signature.content_ensures.is_empty() {
        b"normal-content-guarantees.v1".hash(commitment);
        Vec::<[u8; 32]>::new().hash(commitment);
        return Ok(());
    }
    let mut pending = Vec::new();
    let mut equations = Vec::with_capacity(signature.content_ensures.len());
    for equation in &signature.content_ensures {
        let mut sides = [
            commit_side(&equation.left, &mut pending, typed, sources, identities)?,
            commit_side(&equation.right, &mut pending, typed, sources, identities)?,
        ];
        sides.sort_unstable();
        let mut row = Commitment(DomainDigestEncoder::new(
            b"omega.content-guarantee-equation.v1",
        ));
        equation.algebra.hash(&mut row);
        sides.hash(&mut row);
        equations.push(row.0.finish());
    }
    if equations.len() > 1 && !equations.is_sorted() {
        equations.sort_unstable();
    }
    b"normal-content-guarantees.v1".hash(commitment);
    equations.hash(commitment);
    Ok(())
}

fn commit_side<'a>(
    term: &'a ProjectedContent,
    pending: &mut Vec<&'a ProjectedContent>,
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<Vec<[u8; 32]>, &'static str> {
    pending.clear();
    pending.push(term);
    let mut parts = Vec::new();
    while let Some(term) = pending.pop() {
        match term {
            ProjectedContent::Separate(children) => pending.extend(children),
            ProjectedContent::Projection {
                domain,
                subject,
                expression,
                ..
            } => {
                let owner =
                    crate::qualifications::domain_identity(typed, sources, *domain, identities)?;
                let mut leaf = Commitment(DomainDigestEncoder::new(
                    b"omega.content-guarantee-projection.v1",
                ));
                identities
                    .text(owner)
                    .ok_or("content guarantee lost its qualification's nominal identity")?
                    .hash(&mut leaf);
                expression.hash(&mut leaf);
                subject.hash(&mut leaf);
                parts.push(leaf.0.finish());
            }
        }
    }
    if parts.len() > 1 && !parts.is_sorted() {
        parts.sort_unstable();
    }
    Ok(parts)
}
