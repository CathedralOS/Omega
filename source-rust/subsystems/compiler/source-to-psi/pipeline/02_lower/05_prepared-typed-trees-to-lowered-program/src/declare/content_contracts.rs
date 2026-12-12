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
    let mut left_parts = Vec::new();
    let mut right_parts = Vec::new();
    let mut equations = Vec::with_capacity(signature.content_ensures.len());
    for equation in &signature.content_ensures {
        commit_side(
            &equation.left,
            &mut pending,
            &mut left_parts,
            typed,
            sources,
            identities,
        )?;
        commit_side(
            &equation.right,
            &mut pending,
            &mut right_parts,
            typed,
            sources,
            identities,
        )?;
        let mut sides = [left_parts.as_slice(), right_parts.as_slice()];
        if sides[0] > sides[1] {
            sides.swap(0, 1);
        }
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
    parts: &mut Vec<[u8; 32]>,
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<(), &'static str> {
    pending.clear();
    pending.push(term);
    parts.clear();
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
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Commitment, DomainDigestEncoder, Hash};

    #[test]
    fn hoisted_side_slices_hash_identically_to_owned_side_vecs() {
        let left = vec![[3u8; 32], [9u8; 32]];
        let right = vec![[1u8; 32]];

        let mut owned_sides = [left.clone(), right.clone()];
        owned_sides.sort_unstable();
        let mut expected = Commitment(DomainDigestEncoder::new(
            b"omega.content-guarantee-equation.v1",
        ));
        owned_sides.hash(&mut expected);

        let mut borrowed_sides = [left.as_slice(), right.as_slice()];
        if borrowed_sides[0] > borrowed_sides[1] {
            borrowed_sides.swap(0, 1);
        }
        let mut actual = Commitment(DomainDigestEncoder::new(
            b"omega.content-guarantee-equation.v1",
        ));
        borrowed_sides.hash(&mut actual);

        assert_eq!(actual.0.finish(), expected.0.finish());
    }
}
