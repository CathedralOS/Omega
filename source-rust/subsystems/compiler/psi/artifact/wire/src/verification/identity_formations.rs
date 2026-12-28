// Validates carried `Id` formation catalogs at decode time (canonical shape only) and during source-bound receiving (kernel replay and exact judgment matching).

use crate::{CodecError, decode_mathematical_proof_evidence};
use mathematical_kernel::{Budget, Term, check_signature, weak_head_normalize};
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
    let fail = |reason: &str| CodecError::InvalidIdentityFormation(reason.into());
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
        Some(budget) => Some(
            check_signature(
                &mut decoded.arena,
                &decoded.proof_evidence.signature,
                budget,
            )
            .map_err(|error| fail(&format!("Id formation fails kernel checking: {error:?}")))?,
        ),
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
            if identity.is_absent()
                || !module
                    .identities
                    .text(*identity)
                    .is_some_and(|text| !text.is_empty())
            {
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
    pub source_owner: std::sync::Arc<str>,
    pub source_carrier: std::sync::Arc<str>,
    pub subject_carriers: Vec<std::sync::Arc<str>>,
    pub subject_origins: Vec<(u32, u32)>, // Inclusive `(start, end)` byte spans; 1:1 with `subject_carriers`.
    pub judgment: Vec<u8>, // Canonical encoded kernel judgment for the stripped `Id` body.
}

/// One shared source signature and its ordered application judgments.
#[derive(Clone, Debug)]
pub struct ExpectedIdentityFormations {
    pub signature: Vec<u8>, // Shared prefix signature encoded with `term = TwoZero`, `expected = Two`.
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
    let fail = |reason: &str| CodecError::InvalidIdentityFormation(reason.into());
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
            || module.identities.text(row.source_owner) != Some(trusted.source_owner.as_ref())
            || module.identities.text(row.source_carrier) != Some(trusted.source_carrier.as_ref())
            || row.subject_origins != trusted.subject_origins
            || row.subject_carriers.len() != trusted.subject_carriers.len()
            || !row
                .subject_carriers
                .iter()
                .zip(&trusted.subject_carriers)
                .all(|(actual, expected)| {
                    module.identities.text(*actual) == Some(expected.as_ref())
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
        let mut value_type = declaration.ty;
        row_evidence.context.clear();
        for _ in &row.subject_carriers {
            let (
                Term::Lambda { domain, body },
                Term::Pi {
                    domain: expected,
                    codomain,
                },
            ) = (decoded.arena.get(term), decoded.arena.get(value_type))
            else {
                return Err(fail("Id formation source telescope differs from its type"));
            };
            if !decoded.arena.structurally_equal(domain, expected) {
                return Err(fail("Id formation changed an exact source subject domain"));
            }
            row_evidence.context.push(domain);
            term = body;
            value_type = codomain;
        }
        row_evidence.level_arity = declaration.level_arity;
        row_evidence.term = term;
        row_evidence.expected = value_type;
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
                source_owner: "sample::Owner".into(),
                source_carrier: "sample::Carrier".into(),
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

    #[test]
    fn source_bound_receiving_reduces_id_formation_through_inductive_recursor() {
        let mut arena = TermArena::new();
        let type0 = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        let type_u0 = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
        let two = arena.insert(Term::Two);
        let zero = arena.insert(Term::TwoZero);
        let v0 = arena.insert(Term::Variable(0));
        let v2 = arena.insert(Term::Variable(2));

        let unit = arena.insert(Term::Constant {
            declaration: 0,
            levels: Vec::new(),
        });
        let tt = arena.insert(Term::Constant {
            declaration: 1,
            levels: Vec::new(),
        });
        let rec_at_1 = arena.insert(Term::Constant {
            declaration: 2,
            levels: vec![Level::Constant(1)],
        });
        let motive_type = arena.insert(Term::Pi {
            domain: unit,
            codomain: type_u0,
        });
        let p_tt = arena.insert(Term::Apply {
            function: v0,
            argument: tt,
        });
        let p_x = arena.insert(Term::Apply {
            function: v2,
            argument: v0,
        });
        let major_pi = arena.insert(Term::Pi {
            domain: unit,
            codomain: p_x,
        });
        let inner_pi = arena.insert(Term::Pi {
            domain: p_tt,
            codomain: major_pi,
        });
        let rec_type = arena.insert(Term::Pi {
            domain: motive_type,
            codomain: inner_pi,
        });
        let id_term = arena.insert(Term::Id {
            ty: two,
            left: zero,
            right: zero,
        });
        let const_type0 = arena.insert(Term::Lambda {
            domain: unit,
            body: type0,
        });
        let rec_motive = arena.insert(Term::Apply {
            function: rec_at_1,
            argument: const_type0,
        });
        let rec_minor = arena.insert(Term::Apply {
            function: rec_motive,
            argument: id_term,
        });
        let iota_body = arena.insert(Term::Apply {
            function: rec_minor,
            argument: tt,
        });
        let prefix = vec![
            Declaration::inductive(0, 0, 1, type0),
            Declaration::constructor(0, 0, 0, unit),
            Declaration::recursor(1, 0, rec_type),
        ];
        let mut full_signature = prefix.clone();
        full_signature.push(Declaration::definition(0, type0, iota_body));

        let proof_evidence = encode_mathematical_proof_evidence(
            &arena,
            &MathematicalProofEvidence {
                signature: full_signature,
                level_arity: 0,
                context: Vec::new(),
                term: zero,
                expected: two,
            },
        )
        .unwrap();
        let shared_signature = encode_mathematical_proof_evidence(
            &arena,
            &MathematicalProofEvidence {
                signature: prefix,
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
                term: iota_body,
                expected: type0,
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
                declaration: 3,
            }],
            proof_evidence,
        };
        let expected = ExpectedIdentityFormations {
            signature: shared_signature,
            rows: vec![ExpectedIdentityFormation {
                source_owner: "sample::Owner".into(),
                source_carrier: "sample::Carrier".into(),
                subject_carriers: Vec::new(),
                subject_origins: Vec::new(),
                judgment,
            }],
        };
        let decoded = decode_module(&encode_module(&module).unwrap()).unwrap();
        verify_identity_formations(&decoded, &expected, &mut Budget::default())
            .expect("checked signature must preserve recursor iota reduction to Term::Id");
    }
}
