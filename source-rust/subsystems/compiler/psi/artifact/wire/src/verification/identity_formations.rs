//! Receive typed `Id` formations without trusting them.
//!
//! The catalog abstracts checked source subjects into ordinary mathematical
//! lambdas. Decoding checks only the catalog's canonical shape: like every
//! other carried mathematical proof evidence, it does not re-decide the encoded
//! judgment (`source-rust/subsystems/compiler/psi/artifact/wire/encoding.md`, mathematical proof evidence records).
//! Source-bound receiving rechecks the signature in the kernel and requires
//! real `Id` bodies; neither an opaque structural-equality row nor a Boolean
//! comparison can stand in for this kernel type constructor.

use crate::{CodecError, decode_mathematical_proof_evidence};
use mathematical_kernel::{
    Budget, Signature, Term, verify_mathematical_proof_evidence, weak_head_normalize,
};
use terminal_psi::TerminalModule;

/// Decode-time check: canonical proof evidence bytes and catalog structure only.
/// Inspection of untrusted bytes runs no kernel, so a large but valid
/// proof evidence is not refused by a fixed decode budget.
pub(crate) fn validate_identity_formations(module: &TerminalModule) -> Result<(), CodecError> {
    receive_catalog(module, None).map(|_| ())
}

/// With `kernel`, also replay the shared signature and reduce every row to the
/// kernel `Id` constructor; only source-bound receiving asks for this.
fn receive_catalog(
    module: &TerminalModule,
    mut kernel: Option<&mut Budget>,
) -> Result<Option<crate::DecodedMathematicalProofEvidence>, CodecError> {
    let catalog = &module.types.identity_formations;
    let fail = |reason: &str| CodecError::InvalidIdentityFormation(reason.to_owned());
    if catalog.rows.is_empty() {
        return if catalog.proof_evidence.is_empty() {
            Ok(None)
        } else {
            Err(fail("empty Id roster carries a proof evidence"))
        };
    }
    let mut decoded = decode_mathematical_proof_evidence(&catalog.proof_evidence)?;
    if decoded.proof_evidence.level_arity != 0
        || !decoded.proof_evidence.context.is_empty()
        || !matches!(
            decoded.arena.get(decoded.proof_evidence.term),
            Term::TwoZero
        )
        || !matches!(
            decoded.arena.get(decoded.proof_evidence.expected),
            Term::Two
        )
    {
        return Err(fail(
            "Id formation catalog is not a closed signature judgment",
        ));
    }
    let signature = match kernel.as_deref_mut() {
        Some(budget) => {
            verify_mathematical_proof_evidence(&mut decoded.arena, &decoded.proof_evidence, budget)
                .map_err(|error| fail(&format!("Id formation fails kernel checking: {error:?}")))?;
            Some(Signature::from_declarations(
                decoded.proof_evidence.signature.clone(),
            ))
        }
        None => None,
    };
    let mut previous = None;
    for row in &catalog.rows {
        if previous.is_some_and(|previous| previous >= row.declaration) {
            return Err(fail("Id formation declarations are not strictly ordered"));
        }
        previous = Some(row.declaration);
        if row.subject_origins.len() != row.subject_carriers.len()
            || row.subject_origins.iter().any(|(start, end)| start > end)
        {
            return Err(fail("Id formation lost its ordered source subject origins"));
        }
        for identity in [&row.source_owner, &row.source_carrier]
            .into_iter()
            .chain(row.subject_carriers.iter())
        {
            if identity.is_absent() || module.identities.text(*identity).is_none_or(str::is_empty) {
                return Err(fail("Id formation has no exact source carrier identity"));
            }
        }
        let declaration = decoded
            .proof_evidence
            .signature
            .get(row.declaration as usize)
            .ok_or_else(|| fail("Id formation declaration is absent"))?;
        // The shared signature check quantified this declaration's exact
        // universe telescope. Source-bound verification below compares it with
        // the independently checked source judgment, including its arity.
        let mut body = declaration
            .body
            .ok_or_else(|| fail("Id formation is an assumption rather than a definition"))?;
        for _ in &row.subject_carriers {
            let Term::Lambda { body: next, .. } = decoded.arena.get(body) else {
                return Err(fail("Id formation lost a source subject binder"));
            };
            body = next;
        }
        let (Some(budget), Some(signature)) = (kernel.as_deref_mut(), signature.as_ref()) else {
            continue;
        };
        let body = weak_head_normalize(&mut decoded.arena, signature, body, budget)
            .map_err(|error| fail(&format!("Id formation reduction failed: {error:?}")))?;
        if !matches!(decoded.arena.get(body), Term::Id { .. }) {
            return Err(fail(
                "Id formation does not retain the kernel Id constructor",
            ));
        }
    }
    Ok(Some(decoded))
}

/// A receiving authority obtains these roots from its own checked source,
/// before untrusted publication. They describe formation, never Id truth.
#[derive(Clone, Debug)]
pub struct ExpectedIdentityFormation {
    pub source_owner: String,
    pub source_carrier: String,
    pub subject_carriers: Vec<String>,
    pub subject_origins: Vec<(u32, u32)>,
    pub judgment: Vec<u8>,
}

/// One shared source signature and its ordered application judgments.
#[derive(Clone, Debug)]
pub struct ExpectedIdentityFormations {
    pub signature: Vec<u8>,
    pub rows: Vec<ExpectedIdentityFormation>,
}

/// Receive the exact checked source Id values and their capture associations.
/// A producer cannot authorize itself by changing a carrier label, swapping
/// subjects, or supplying a different well-typed Id in the same universe.
pub fn verify_identity_formations(
    module: &TerminalModule,
    expected: &ExpectedIdentityFormations,
    budget: &mut Budget,
) -> Result<(), CodecError> {
    let fail = |reason: &str| CodecError::InvalidIdentityFormation(reason.to_owned());
    if module.types.identity_formations.rows.len() != expected.rows.len() {
        return Err(fail("Id formation source roster differs from the receiver"));
    }
    let Some(decoded) = receive_catalog(module, Some(budget))? else {
        return Ok(());
    };
    let rows = &module.types.identity_formations.rows;
    let prefix = rows[0].declaration as usize;
    if prefix.checked_add(rows.len()) != Some(decoded.proof_evidence.signature.len()) {
        return Err(fail("Id formation signature has unassociated declarations"));
    }
    let shared = crate::encode_mathematical_proof_evidence(
        &decoded.arena,
        &mathematical_kernel::MathematicalProofEvidence {
            signature: decoded.proof_evidence.signature[..prefix].to_vec(),
            level_arity: 0,
            context: Vec::new(),
            term: decoded.proof_evidence.term,
            expected: decoded.proof_evidence.expected,
        },
    )?;
    if shared != expected.signature {
        return Err(fail(
            "Id formation signature differs from the receiver's checked source",
        ));
    }
    let mut row_evidence = mathematical_kernel::MathematicalProofEvidence {
        signature: Vec::new(),
        level_arity: 0,
        context: Vec::new(),
        term: decoded.proof_evidence.term,
        expected: decoded.proof_evidence.expected,
    };
    for (position, (row, trusted)) in rows.iter().zip(&expected.rows).enumerate() {
        if row.declaration as usize != prefix + position
            || module.identities.text(row.source_owner) != Some(trusted.source_owner.as_str())
            || module.identities.text(row.source_carrier) != Some(trusted.source_carrier.as_str())
            || row.subject_origins != trusted.subject_origins
            || row.subject_carriers.len() != trusted.subject_carriers.len()
            || !row
                .subject_carriers
                .iter()
                .zip(&trusted.subject_carriers)
                .all(|(actual, expected)| {
                    module.identities.text(*actual) == Some(expected.as_str())
                })
        {
            return Err(fail(
                "Id formation source carrier or subject association differs from the receiver",
            ));
        }
        let declaration = &decoded.proof_evidence.signature[row.declaration as usize];
        let mut term = declaration
            .body
            .ok_or_else(|| fail("Id formation has no checked body"))?;
        let mut ty = declaration.ty;
        row_evidence.context.clear();
        for _ in &row.subject_carriers {
            let (
                Term::Lambda { domain, body },
                Term::Pi {
                    domain: expected,
                    codomain,
                },
            ) = (decoded.arena.get(term), decoded.arena.get(ty))
            else {
                return Err(fail("Id formation source telescope differs from its type"));
            };
            if !decoded.arena.structurally_equal(domain, expected) {
                return Err(fail("Id formation changed an exact source subject domain"));
            }
            row_evidence.context.push(domain);
            term = body;
            ty = codomain;
        }
        row_evidence.level_arity = declaration.level_arity;
        row_evidence.term = term;
        row_evidence.expected = ty;
        let actual = crate::encode_mathematical_proof_evidence(&decoded.arena, &row_evidence)?;
        if actual != trusted.judgment {
            return Err(fail(
                "Id value differs from the receiver's checked source formation",
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{decode_module, encode_mathematical_proof_evidence, encode_module};
    use mathematical_kernel::{Declaration, Level, MathematicalProofEvidence, Sort, TermArena};
    use terminal_psi::{
        TerminalIdentityFormation, TerminalIdentityFormations, TerminalIdentityTableBuilder,
    };

    /// One closed Id-formation row whose declaration body is `body : ty`,
    /// together with the roots a source-bound receiver would supply.
    fn catalog(id_body: bool) -> (TerminalModule, ExpectedIdentityFormations) {
        let mut arena = TermArena::new();
        let two = arena.insert(Term::Two);
        let zero = arena.insert(Term::TwoZero);
        let universe = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        // The negative twin keeps every structural property and changes only
        // the body, to one the kernel refuses: `TwoZero` is not a type.
        let body = if id_body {
            arena.insert(Term::Id {
                ty: two,
                left: zero,
                right: zero,
            })
        } else {
            zero
        };
        let proof_evidence = encode_mathematical_proof_evidence(
            &arena,
            &MathematicalProofEvidence {
                signature: vec![Declaration::definition(0, universe, body)],
                level_arity: 0,
                context: Vec::new(),
                term: zero,
                expected: two,
            },
        )
        .unwrap();
        let signature = encode_mathematical_proof_evidence(
            &arena,
            &MathematicalProofEvidence {
                signature: Vec::new(),
                level_arity: 0,
                context: Vec::new(),
                term: zero,
                expected: two,
            },
        )
        .unwrap();
        let judgment = encode_mathematical_proof_evidence(
            &arena,
            &MathematicalProofEvidence {
                signature: Vec::new(),
                level_arity: 0,
                context: Vec::new(),
                term: body,
                expected: universe,
            },
        )
        .unwrap();
        let mut names = TerminalIdentityTableBuilder::default();
        let source_owner = names.intern("sample::Owner");
        let source_carrier = names.intern("sample::Carrier");
        let mut module = TerminalModule::declarations();
        module.identities = names.build();
        module.types.identity_formations = TerminalIdentityFormations {
            rows: vec![TerminalIdentityFormation {
                source_owner,
                source_carrier,
                subject_carriers: Vec::new(),
                subject_origins: Vec::new(),
                declaration: 0,
            }],
            proof_evidence,
        };
        let expected = ExpectedIdentityFormations {
            signature,
            rows: vec![ExpectedIdentityFormation {
                source_owner: "sample::Owner".to_owned(),
                source_carrier: "sample::Carrier".to_owned(),
                subject_carriers: Vec::new(),
                subject_origins: Vec::new(),
                judgment,
            }],
        };
        (module, expected)
    }

    #[test]
    fn source_bound_receiving_accepts_a_kernel_checked_id_formation() {
        let (module, expected) = catalog(true);
        let decoded = decode_module(&encode_module(&module).unwrap()).unwrap();
        assert_eq!(decoded, module);
        verify_identity_formations(&decoded, &expected, &mut Budget::default()).unwrap();
    }

    #[test]
    fn decoding_does_not_replay_the_kernel_but_source_bound_receiving_does() {
        let (module, expected) = catalog(false);
        let decoded = decode_module(&encode_module(&module).unwrap())
            .expect("inspection checks canonical shape, not the carried judgment");
        assert_eq!(decoded, module);
        let refusal = verify_identity_formations(&decoded, &expected, &mut Budget::default())
            .expect_err("source-bound receiving replays the kernel");
        assert!(
            matches!(&refusal, CodecError::InvalidIdentityFormation(reason)
                if reason.starts_with("Id formation fails kernel checking")),
            "{refusal:?}"
        );
    }
}
