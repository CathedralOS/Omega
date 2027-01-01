// Independent receiver verification of saved `PSIMEX\0\0` named mathematical
// exports in a fresh `mathematical_kernel` context.
//
// Decode-time validation (`decode_named_mathematical_exports`) checks only
// canonical wire encoding, ordering, and bounds without running the proof
// kernel. This module performs the explicit receiving-host check specified by
// `wiki/spec/terminal-psi/product.md#named-mathematical-exports`:
//   1. Validate structural invariants of `NamedMathematicalExports`.
//   2. Check the entire shared `PSICORE\0` signature once in a fresh kernel
//      context via `check_signature_with_attribution` within `budget`.
//   3. Recompute every root's conversion-independent assumption closure via
//      `assumption_closure` and reject any forged, stripped, or missing
//      assumption metadata.
//   4. For each caller-requested `ExpectedMathematicalExport`, locate the exact
//      root by `(package_identity, module_path, canonical_name)`, verify a
//      transparent definition (`body.is_some()`), matching `level_arity`, and
//      kernel convertibility against the caller's expected statement, and
//      enforce per-root independent assumption grants.
//
// Scope boundary: verification establishes the supplied mathematical judgments
// under the admitted assumptions; it never grants execution authority or binds
// an artifact to a source revision without separate producer provenance.

use std::fmt;

use mathematical_kernel::{
    Budget, Context, CoreError, DeclarationKind, SignatureCheckError, Term, TermArena, TermHandle,
    assumption_closure, check_signature_with_attribution, convertible, infer_sort, sorts_equal,
};

use crate::{
    CodecError, NamedMathematicalAssumptionIdentity, NamedMathematicalExports,
    decode_mathematical_proof_evidence, encode_mathematical_proof_evidence,
};

/// Re-exported kernel conversion budget so `terminal-codec` callers can pass
/// budgets without duplicating a direct `mathematical-kernel` dependency.
pub type MathematicalKernelBudget = Budget;

/// Caller-supplied expected statement for a requested named mathematical export.
#[derive(Clone, Debug)]
pub enum ExpectedMathematicalStatement {
    /// A kernel type term in `arena`. Any `Term::Constant` references inside
    /// `ty` refer to declaration indices in the artifact's shared signature.
    Term { arena: TermArena, ty: TermHandle },
    /// A canonical `PSICORE\0` encoded `MathematicalProofEvidence` whose
    /// `expected` type (and optional non-empty `signature` prefix, which must
    /// match the artifact's shared signature prefix) states the expected type.
    EncodedJudgment(Box<[u8]>),
}

/// One named mathematical export requested and constrained by an independent
/// receiver.
#[derive(Clone, Debug)]
pub struct ExpectedMathematicalExport {
    pub package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub module_path: Box<str>,
    pub canonical_name: Box<str>,
    pub expected_level_arity: u32,
    pub expected_statement: ExpectedMathematicalStatement,
    pub allowed_assumptions: Box<[NamedMathematicalAssumptionIdentity]>,
}

/// Verified metadata for one caller-requested named mathematical export root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedMathematicalExportRoot {
    pub package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub module_path: Box<str>,
    pub canonical_name: Box<str>,
    pub source_content_digest: [u8; 32],
    pub declaration_index: u32,
    pub level_arity: u32,
    pub assumptions: Box<[NamedMathematicalAssumptionIdentity]>,
}

/// Summary returned after independent fresh-kernel verification succeeds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNamedMathematicalExports {
    pub declaration_count: u32,
    pub roots: Box<[VerifiedMathematicalExportRoot]>,
}

/// Fail-closed refusal reasons from independent receiver verification of a
/// `PSIMEX\0\0` named mathematical exports section.
#[derive(Debug)]
pub enum NamedMathematicalExportVerificationError {
    MissingSection,
    Wire(CodecError),
    KernelSignature(SignatureCheckError),
    KernelStatement {
        canonical_name: Box<str>,
        error: CoreError,
    },
    MissingRoot {
        package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
        module_path: Box<str>,
        canonical_name: Box<str>,
    },
    OpaqueOrInvalidRoot {
        canonical_name: Box<str>,
        declaration_index: u32,
    },
    LevelArityMismatch {
        canonical_name: Box<str>,
        expected: u32,
        actual: u32,
    },
    InvalidExpectedStatement {
        canonical_name: Box<str>,
        reason: &'static str,
    },
    StatementMismatch {
        canonical_name: Box<str>,
    },
    MissingAssumptionRow {
        canonical_name: Box<str>,
        declaration_index: u32,
    },
    AssumptionClosureMismatch {
        canonical_name: Box<str>,
        stored: Box<[u32]>,
        recomputed: Box<[u32]>,
    },
    UngrantedAssumptions {
        canonical_name: Box<str>,
        ungranted: Box<[NamedMathematicalAssumptionIdentity]>,
    },
}

impl fmt::Display for NamedMathematicalExportVerificationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingSection => {
                write!(
                    formatter,
                    "artifact carries no named mathematical exports section"
                )
            }
            Self::Wire(error) => {
                write!(formatter, "named mathematical exports wire error: {error}")
            }
            Self::KernelSignature(error) => {
                write!(
                    formatter,
                    "shared mathematical signature failed kernel checking at declaration {}: {:?}",
                    error.declaration, error.error
                )
            }
            Self::KernelStatement {
                canonical_name,
                error,
            } => write!(
                formatter,
                "statement check for `{canonical_name}` failed in kernel: {error:?}"
            ),
            Self::MissingRoot {
                module_path,
                canonical_name,
                ..
            } => write!(
                formatter,
                "requested mathematical export `{module_path}::{canonical_name}` is absent"
            ),
            Self::OpaqueOrInvalidRoot {
                canonical_name,
                declaration_index,
            } => write!(
                formatter,
                "mathematical export `{canonical_name}` (declaration {declaration_index}) is not a transparent definition"
            ),
            Self::LevelArityMismatch {
                canonical_name,
                expected,
                actual,
            } => write!(
                formatter,
                "mathematical export `{canonical_name}` has universe arity {actual}, expected {expected}"
            ),
            Self::InvalidExpectedStatement {
                canonical_name,
                reason,
            } => write!(
                formatter,
                "expected statement for `{canonical_name}` is invalid: {reason}"
            ),
            Self::StatementMismatch { canonical_name } => write!(
                formatter,
                "mathematical export `{canonical_name}` statement is not convertible to expected type"
            ),
            Self::MissingAssumptionRow {
                canonical_name,
                declaration_index,
            } => write!(
                formatter,
                "assumption declaration {declaration_index} used by `{canonical_name}` is missing from assumptions table"
            ),
            Self::AssumptionClosureMismatch {
                canonical_name,
                stored,
                recomputed,
            } => write!(
                formatter,
                "stored assumption closure {stored:?} for `{canonical_name}` disagrees with kernel closure {recomputed:?}"
            ),
            Self::UngrantedAssumptions {
                canonical_name,
                ungranted,
            } => write!(
                formatter,
                "mathematical export `{canonical_name}` depends on {} ungranted assumption(s)",
                ungranted.len()
            ),
        }
    }
}

impl std::error::Error for NamedMathematicalExportVerificationError {}

/// Verifies a decoded `NamedMathematicalExports` table in a fresh kernel
/// context against caller-supplied expected roots, statements, and per-root
/// assumption grants.
pub fn verify_named_mathematical_exports(
    exports: &NamedMathematicalExports,
    expected: &[ExpectedMathematicalExport],
    budget: &mut Budget,
) -> Result<VerifiedNamedMathematicalExports, NamedMathematicalExportVerificationError> {
    validate_table_structure(exports)?;

    let mut arena = exports.arena.clone();
    let checked_signature =
        check_signature_with_attribution(&mut arena, &exports.declarations, budget)
            .map_err(NamedMathematicalExportVerificationError::KernelSignature)?;

    // Recompute every root's conversion-independent assumption closure and
    // reject any forged, stripped, or inconsistent assumption table before
    // admitting any requested root.
    for root in &exports.roots {
        let recomputed = assumption_closure(&arena, &checked_signature, &[root.declaration_index]);
        for &declaration_index in &recomputed {
            if find_assumption_row(exports, declaration_index).is_none() {
                return Err(
                    NamedMathematicalExportVerificationError::MissingAssumptionRow {
                        canonical_name: root.canonical_name.clone(),
                        declaration_index,
                    },
                );
            }
        }
        let stored: Vec<u32> = root
            .assumption_indices
            .iter()
            .map(|&assumption_index| {
                exports.assumptions[assumption_index as usize].declaration_index
            })
            .collect();
        if stored != recomputed {
            return Err(
                NamedMathematicalExportVerificationError::AssumptionClosureMismatch {
                    canonical_name: root.canonical_name.clone(),
                    stored: stored.into_boxed_slice(),
                    recomputed: recomputed.into_boxed_slice(),
                },
            );
        }
    }

    let mut verified_roots = Vec::with_capacity(expected.len());
    for request in expected {
        let root = find_root(
            exports,
            request.package_identity,
            request.module_path.as_ref(),
            request.canonical_name.as_ref(),
        )
        .ok_or_else(|| NamedMathematicalExportVerificationError::MissingRoot {
            package_identity: request.package_identity,
            module_path: request.module_path.clone(),
            canonical_name: request.canonical_name.clone(),
        })?;

        let declaration_slot = usize::try_from(root.declaration_index).map_err(|_| {
            NamedMathematicalExportVerificationError::OpaqueOrInvalidRoot {
                canonical_name: request.canonical_name.clone(),
                declaration_index: root.declaration_index,
            }
        })?;
        let declaration = exports.declarations.get(declaration_slot).ok_or_else(|| {
            NamedMathematicalExportVerificationError::OpaqueOrInvalidRoot {
                canonical_name: request.canonical_name.clone(),
                declaration_index: root.declaration_index,
            }
        })?;
        if declaration.body.is_none() {
            return Err(
                NamedMathematicalExportVerificationError::OpaqueOrInvalidRoot {
                    canonical_name: request.canonical_name.clone(),
                    declaration_index: root.declaration_index,
                },
            );
        }
        if declaration.level_arity != request.expected_level_arity {
            return Err(
                NamedMathematicalExportVerificationError::LevelArityMismatch {
                    canonical_name: request.canonical_name.clone(),
                    expected: request.expected_level_arity,
                    actual: declaration.level_arity,
                },
            );
        }

        let expected_ty = resolve_expected_statement(
            exports,
            &mut arena,
            request.canonical_name.as_ref(),
            request.expected_level_arity,
            &request.expected_statement,
        )?;

        let context = Context::with_level_arity(request.expected_level_arity)
            .with_signature(checked_signature.clone());
        let actual_sort =
            infer_sort(&mut arena, &context, declaration.ty, budget).map_err(|error| {
                NamedMathematicalExportVerificationError::KernelStatement {
                    canonical_name: request.canonical_name.clone(),
                    error,
                }
            })?;
        let expected_sort =
            infer_sort(&mut arena, &context, expected_ty, budget).map_err(|error| {
                NamedMathematicalExportVerificationError::KernelStatement {
                    canonical_name: request.canonical_name.clone(),
                    error,
                }
            })?;
        if !sorts_equal(&actual_sort, &expected_sort) {
            return Err(
                NamedMathematicalExportVerificationError::StatementMismatch {
                    canonical_name: request.canonical_name.clone(),
                },
            );
        }
        let shared_sort = arena.insert(Term::Sort(expected_sort));
        let types_equal = convertible(
            &mut arena,
            &context,
            declaration.ty,
            expected_ty,
            shared_sort,
            budget,
        )
        .map_err(
            |error| NamedMathematicalExportVerificationError::KernelStatement {
                canonical_name: request.canonical_name.clone(),
                error,
            },
        )?;
        if !types_equal {
            return Err(
                NamedMathematicalExportVerificationError::StatementMismatch {
                    canonical_name: request.canonical_name.clone(),
                },
            );
        }

        // Enforce per-root independent assumption grants from the recomputed
        // closure. An ungranted assumption used only by another root never
        // affects this root.
        let recomputed = assumption_closure(&arena, &checked_signature, &[root.declaration_index]);
        let mut root_assumptions = Vec::with_capacity(recomputed.len());
        let mut ungranted = Vec::new();
        for declaration_index in recomputed {
            let row = find_assumption_row(exports, declaration_index).ok_or_else(|| {
                NamedMathematicalExportVerificationError::MissingAssumptionRow {
                    canonical_name: request.canonical_name.clone(),
                    declaration_index,
                }
            })?;
            root_assumptions.push(row.identity.clone());
            if !request.allowed_assumptions.contains(&row.identity) {
                ungranted.push(row.identity.clone());
            }
        }
        if !ungranted.is_empty() {
            return Err(
                NamedMathematicalExportVerificationError::UngrantedAssumptions {
                    canonical_name: request.canonical_name.clone(),
                    ungranted: ungranted.into_boxed_slice(),
                },
            );
        }

        verified_roots.push(VerifiedMathematicalExportRoot {
            package_identity: root.package_identity,
            module_path: root.module_path.clone(),
            canonical_name: root.canonical_name.clone(),
            source_content_digest: root.source_content_digest,
            declaration_index: root.declaration_index,
            level_arity: declaration.level_arity,
            assumptions: root_assumptions.into_boxed_slice(),
        });
    }

    let declaration_count = u32::try_from(exports.declarations.len()).map_err(|_| {
        NamedMathematicalExportVerificationError::Wire(
            CodecError::MalformedMathematicalProofEvidence(
                "shared mathematical signature declaration count exceeds u32",
            ),
        )
    })?;
    Ok(VerifiedNamedMathematicalExports {
        declaration_count,
        roots: verified_roots.into_boxed_slice(),
    })
}

fn validate_table_structure(
    exports: &NamedMathematicalExports,
) -> Result<(), NamedMathematicalExportVerificationError> {
    if exports.roots.is_empty() {
        return Err(NamedMathematicalExportVerificationError::Wire(
            CodecError::MalformedMathematicalProofEvidence(
                "named mathematical exports section must contain at least one root",
            ),
        ));
    }
    let declaration_count = exports.declarations.len();
    let mut previous_assumption_declaration: Option<u32> = None;
    for row in &exports.assumptions {
        let index = usize::try_from(row.declaration_index).map_err(|_| {
            NamedMathematicalExportVerificationError::Wire(
                CodecError::MalformedMathematicalProofEvidence(
                    "assumption declaration index too large",
                ),
            )
        })?;
        let declaration = exports.declarations.get(index).ok_or(
            NamedMathematicalExportVerificationError::Wire(
                CodecError::MalformedMathematicalProofEvidence(
                    "assumption declaration index outside shared signature",
                ),
            ),
        )?;
        if declaration.body.is_some() || !matches!(declaration.kind, DeclarationKind::Ordinary) {
            return Err(NamedMathematicalExportVerificationError::Wire(
                CodecError::MalformedMathematicalProofEvidence(
                    "assumption declaration must be an opaque ordinary assumption",
                ),
            ));
        }
        if let Some(previous) = previous_assumption_declaration
            && row.declaration_index <= previous
        {
            return Err(NamedMathematicalExportVerificationError::Wire(
                CodecError::MalformedMathematicalProofEvidence(
                    "named mathematical export assumptions must be strictly ordered by declaration index",
                ),
            ));
        }
        previous_assumption_declaration = Some(row.declaration_index);
    }

    let assumption_count = exports.assumptions.len();
    let mut previous_root: Option<(Option<semantic_vocabulary::PackageKeyIdentity>, &str, &str)> =
        None;
    for root in &exports.roots {
        let key = (
            root.package_identity,
            root.module_path.as_ref(),
            root.canonical_name.as_ref(),
        );
        if let Some(previous) = previous_root
            && key <= previous
        {
            return Err(NamedMathematicalExportVerificationError::Wire(
                CodecError::MalformedMathematicalProofEvidence(
                    "named mathematical export roots must be strictly ordered by canonical identity",
                ),
            ));
        }
        previous_root = Some(key);

        let declaration_index = usize::try_from(root.declaration_index).map_err(|_| {
            NamedMathematicalExportVerificationError::OpaqueOrInvalidRoot {
                canonical_name: root.canonical_name.clone(),
                declaration_index: root.declaration_index,
            }
        })?;
        if declaration_index >= declaration_count
            || exports.declarations[declaration_index].body.is_none()
        {
            return Err(
                NamedMathematicalExportVerificationError::OpaqueOrInvalidRoot {
                    canonical_name: root.canonical_name.clone(),
                    declaration_index: root.declaration_index,
                },
            );
        }

        let mut previous_assumption_index: Option<u32> = None;
        for &assumption_index in &root.assumption_indices {
            let slot = usize::try_from(assumption_index).map_err(|_| {
                NamedMathematicalExportVerificationError::Wire(
                    CodecError::MalformedMathematicalProofEvidence("assumption index too large"),
                )
            })?;
            if slot >= assumption_count {
                return Err(NamedMathematicalExportVerificationError::Wire(
                    CodecError::MalformedMathematicalProofEvidence(
                        "root assumption index outside assumptions table",
                    ),
                ));
            }
            if let Some(previous) = previous_assumption_index
                && assumption_index <= previous
            {
                return Err(NamedMathematicalExportVerificationError::Wire(
                    CodecError::MalformedMathematicalProofEvidence(
                        "root assumption indices must be strictly increasing",
                    ),
                ));
            }
            previous_assumption_index = Some(assumption_index);
        }
    }
    Ok(())
}

fn find_assumption_row(
    exports: &NamedMathematicalExports,
    declaration_index: u32,
) -> Option<&crate::NamedMathematicalAssumptionRow> {
    let slot = exports
        .assumptions
        .binary_search_by_key(&declaration_index, |row| row.declaration_index)
        .ok()?;
    exports.assumptions.get(slot)
}

fn find_root<'exports>(
    exports: &'exports NamedMathematicalExports,
    package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    module_path: &str,
    canonical_name: &str,
) -> Option<&'exports crate::NamedMathematicalExportRoot> {
    let target = (package_identity, module_path, canonical_name);
    let slot = exports
        .roots
        .binary_search_by(|root| {
            (
                root.package_identity,
                root.module_path.as_ref(),
                root.canonical_name.as_ref(),
            )
                .cmp(&target)
        })
        .ok()?;
    exports.roots.get(slot)
}

fn resolve_expected_statement(
    exports: &NamedMathematicalExports,
    destination: &mut TermArena,
    canonical_name: &str,
    expected_level_arity: u32,
    statement: &ExpectedMathematicalStatement,
) -> Result<TermHandle, NamedMathematicalExportVerificationError> {
    match statement {
        ExpectedMathematicalStatement::Term { arena, ty } => {
            copy_term_into_arena(arena, destination, *ty).map_err(|reason| {
                NamedMathematicalExportVerificationError::InvalidExpectedStatement {
                    canonical_name: Box::from(canonical_name),
                    reason,
                }
            })
        }
        ExpectedMathematicalStatement::EncodedJudgment(bytes) => {
            let decoded = decode_mathematical_proof_evidence(bytes)
                .map_err(NamedMathematicalExportVerificationError::Wire)?;
            if !decoded.proof_evidence.context.is_empty() {
                return Err(
                    NamedMathematicalExportVerificationError::InvalidExpectedStatement {
                        canonical_name: Box::from(canonical_name),
                        reason: "expected judgment must have an empty local context",
                    },
                );
            }
            if decoded.proof_evidence.level_arity != expected_level_arity {
                return Err(
                    NamedMathematicalExportVerificationError::InvalidExpectedStatement {
                        canonical_name: Box::from(canonical_name),
                        reason: "expected judgment level arity disagrees with requested arity",
                    },
                );
            }
            let prefix_len = decoded.proof_evidence.signature.len();
            if prefix_len > 0 {
                if prefix_len > exports.declarations.len() {
                    return Err(
                        NamedMathematicalExportVerificationError::InvalidExpectedStatement {
                            canonical_name: Box::from(canonical_name),
                            reason: "expected judgment signature prefix exceeds artifact signature",
                        },
                    );
                }
                let mut expected_arena = decoded.arena.clone();
                let expected_zero = expected_arena.insert(Term::TwoZero);
                let expected_two = expected_arena.insert(Term::Two);
                let expected_prefix = encode_mathematical_proof_evidence(
                    &expected_arena,
                    &mathematical_kernel::MathematicalProofEvidence {
                        signature: decoded.proof_evidence.signature.clone(),
                        level_arity: 0,
                        context: Vec::new(),
                        term: expected_zero,
                        expected: expected_two,
                    },
                )
                .map_err(NamedMathematicalExportVerificationError::Wire)?;
                let mut actual_arena = exports.arena.clone();
                let actual_zero = actual_arena.insert(Term::TwoZero);
                let actual_two = actual_arena.insert(Term::Two);
                let actual_prefix = encode_mathematical_proof_evidence(
                    &actual_arena,
                    &mathematical_kernel::MathematicalProofEvidence {
                        signature: exports.declarations[..prefix_len].to_vec(),
                        level_arity: 0,
                        context: Vec::new(),
                        term: actual_zero,
                        expected: actual_two,
                    },
                )
                .map_err(NamedMathematicalExportVerificationError::Wire)?;
                if expected_prefix != actual_prefix {
                    return Err(
                        NamedMathematicalExportVerificationError::InvalidExpectedStatement {
                            canonical_name: Box::from(canonical_name),
                            reason: "expected judgment signature prefix disagrees with artifact signature",
                        },
                    );
                }
            }
            copy_term_into_arena(&decoded.arena, destination, decoded.proof_evidence.expected)
                .map_err(|reason| {
                    NamedMathematicalExportVerificationError::InvalidExpectedStatement {
                        canonical_name: Box::from(canonical_name),
                        reason,
                    }
                })
        }
    }
}

/// Iteratively copies `root` from `source` into `destination`, failing closed on
/// `Term::Dummy` and avoiding host stack recursion on deep terms.
fn copy_term_into_arena(
    source: &TermArena,
    destination: &mut TermArena,
    root: TermHandle,
) -> Result<TermHandle, &'static str> {
    enum Step {
        Visit(TermHandle),
        Emit(TermHandle),
    }

    let mut mapped: Vec<Option<TermHandle>> = Vec::new();
    let mut pending = vec![Step::Visit(root)];

    while let Some(step) = pending.pop() {
        match step {
            Step::Visit(handle) => {
                let slot = handle.arena_index() as usize;
                if mapped.get(slot).and_then(|entry| *entry).is_some() {
                    continue;
                }
                let term = source.get(handle);
                pending.push(Step::Emit(handle));
                match term {
                    Term::Dummy => return Err("expected statement contains a dummy term"),
                    Term::Variable(_)
                    | Term::Sort(_)
                    | Term::Two
                    | Term::TwoZero
                    | Term::TwoOne
                    | Term::Empty
                    | Term::Constant { .. } => {}
                    Term::Pi { domain, codomain } | Term::Sigma { domain, codomain } => {
                        pending.push(Step::Visit(codomain));
                        pending.push(Step::Visit(domain));
                    }
                    Term::Lambda { domain, body } => {
                        pending.push(Step::Visit(body));
                        pending.push(Step::Visit(domain));
                    }
                    Term::Apply { function, argument } => {
                        pending.push(Step::Visit(argument));
                        pending.push(Step::Visit(function));
                    }
                    Term::Pair { first, second } => {
                        pending.push(Step::Visit(second));
                        pending.push(Step::Visit(first));
                    }
                    Term::Fst { pair } | Term::Snd { pair } => {
                        pending.push(Step::Visit(pair));
                    }
                    Term::CaseTwo {
                        motive,
                        zero_branch,
                        one_branch,
                        scrutinee,
                    } => {
                        pending.push(Step::Visit(scrutinee));
                        pending.push(Step::Visit(one_branch));
                        pending.push(Step::Visit(zero_branch));
                        pending.push(Step::Visit(motive));
                    }
                    Term::Id { ty, left, right } => {
                        pending.push(Step::Visit(right));
                        pending.push(Step::Visit(left));
                        pending.push(Step::Visit(ty));
                    }
                    Term::Refl { ty, value }
                    | Term::SquashIntro { ty, value }
                    | Term::BoxIntro { ty, value } => {
                        pending.push(Step::Visit(value));
                        pending.push(Step::Visit(ty));
                    }
                    Term::IdEliminate {
                        motive,
                        base,
                        endpoint,
                        proof,
                    } => {
                        pending.push(Step::Visit(proof));
                        pending.push(Step::Visit(endpoint));
                        pending.push(Step::Visit(base));
                        pending.push(Step::Visit(motive));
                    }
                    Term::EmptyEliminate { ty, scrutinee } => {
                        pending.push(Step::Visit(scrutinee));
                        pending.push(Step::Visit(ty));
                    }
                    Term::Squash { ty } | Term::Box { ty } => {
                        pending.push(Step::Visit(ty));
                    }
                    Term::SquashEliminate {
                        proposition,
                        function,
                        scrutinee,
                    } => {
                        pending.push(Step::Visit(scrutinee));
                        pending.push(Step::Visit(function));
                        pending.push(Step::Visit(proposition));
                    }
                    Term::BoxEliminate {
                        motive,
                        body,
                        scrutinee,
                    } => {
                        pending.push(Step::Visit(scrutinee));
                        pending.push(Step::Visit(body));
                        pending.push(Step::Visit(motive));
                    }
                }
            }
            Step::Emit(handle) => {
                let slot = handle.arena_index() as usize;
                if mapped.get(slot).and_then(|entry| *entry).is_some() {
                    continue;
                }
                let lookup = |child: TermHandle| -> TermHandle {
                    mapped[child.arena_index() as usize]
                        .expect("child term must be emitted before parent")
                };
                let rebuilt = match source.get(handle) {
                    Term::Dummy => return Err("expected statement contains a dummy term"),
                    Term::Variable(index) => Term::Variable(index),
                    Term::Sort(sort) => Term::Sort(sort),
                    Term::Pi { domain, codomain } => Term::Pi {
                        domain: lookup(domain),
                        codomain: lookup(codomain),
                    },
                    Term::Lambda { domain, body } => Term::Lambda {
                        domain: lookup(domain),
                        body: lookup(body),
                    },
                    Term::Apply { function, argument } => Term::Apply {
                        function: lookup(function),
                        argument: lookup(argument),
                    },
                    Term::Sigma { domain, codomain } => Term::Sigma {
                        domain: lookup(domain),
                        codomain: lookup(codomain),
                    },
                    Term::Pair { first, second } => Term::Pair {
                        first: lookup(first),
                        second: lookup(second),
                    },
                    Term::Fst { pair } => Term::Fst { pair: lookup(pair) },
                    Term::Snd { pair } => Term::Snd { pair: lookup(pair) },
                    Term::Two => Term::Two,
                    Term::TwoZero => Term::TwoZero,
                    Term::TwoOne => Term::TwoOne,
                    Term::CaseTwo {
                        motive,
                        zero_branch,
                        one_branch,
                        scrutinee,
                    } => Term::CaseTwo {
                        motive: lookup(motive),
                        zero_branch: lookup(zero_branch),
                        one_branch: lookup(one_branch),
                        scrutinee: lookup(scrutinee),
                    },
                    Term::Id { ty, left, right } => Term::Id {
                        ty: lookup(ty),
                        left: lookup(left),
                        right: lookup(right),
                    },
                    Term::Refl { ty, value } => Term::Refl {
                        ty: lookup(ty),
                        value: lookup(value),
                    },
                    Term::IdEliminate {
                        motive,
                        base,
                        endpoint,
                        proof,
                    } => Term::IdEliminate {
                        motive: lookup(motive),
                        base: lookup(base),
                        endpoint: lookup(endpoint),
                        proof: lookup(proof),
                    },
                    Term::Empty => Term::Empty,
                    Term::EmptyEliminate { ty, scrutinee } => Term::EmptyEliminate {
                        ty: lookup(ty),
                        scrutinee: lookup(scrutinee),
                    },
                    Term::Squash { ty } => Term::Squash { ty: lookup(ty) },
                    Term::SquashIntro { ty, value } => Term::SquashIntro {
                        ty: lookup(ty),
                        value: lookup(value),
                    },
                    Term::SquashEliminate {
                        proposition,
                        function,
                        scrutinee,
                    } => Term::SquashEliminate {
                        proposition: lookup(proposition),
                        function: lookup(function),
                        scrutinee: lookup(scrutinee),
                    },
                    Term::Box { ty } => Term::Box { ty: lookup(ty) },
                    Term::BoxIntro { ty, value } => Term::BoxIntro {
                        ty: lookup(ty),
                        value: lookup(value),
                    },
                    Term::BoxEliminate {
                        motive,
                        body,
                        scrutinee,
                    } => Term::BoxEliminate {
                        motive: lookup(motive),
                        body: lookup(body),
                        scrutinee: lookup(scrutinee),
                    },
                    Term::Constant {
                        declaration,
                        levels,
                    } => Term::Constant {
                        declaration,
                        levels,
                    },
                };
                let inserted = destination.insert(rebuilt);
                if mapped.len() <= slot {
                    mapped.resize(slot + 1, None);
                }
                mapped[slot] = Some(inserted);
            }
        }
    }

    mapped
        .get(root.arena_index() as usize)
        .and_then(|entry| *entry)
        .ok_or("failed to copy root term into fresh kernel arena")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        NamedMathematicalAssumptionRow, NamedMathematicalExportRoot,
        decode_named_mathematical_exports, encode_named_mathematical_exports,
    };
    use mathematical_kernel::{Declaration, Level, Sort};

    fn sample_assumption_identity(
        name: &str,
        digest_byte: u8,
    ) -> NamedMathematicalAssumptionIdentity {
        NamedMathematicalAssumptionIdentity::Declared {
            package_identity: semantic_vocabulary::PackageKeyIdentity::from_digest([0x33; 32]),
            module_path: Box::from("axioms.omg"),
            canonical_name: Box::from(name),
            source_content_digest: [digest_byte; 32],
        }
    }

    /// Builds a valid `NamedMathematicalExports` containing:
    /// - decl 0: opaque assumption `choose : Squash Two -> Two`
    /// - decl 1: transparent root `uses_choose : Squash Two -> Two = \p. choose p`
    /// - decl 2: transparent root `pure_id : Two -> Two = \x. x`
    fn sample_exports() -> (
        NamedMathematicalExports,
        NamedMathematicalAssumptionIdentity,
        Option<semantic_vocabulary::PackageKeyIdentity>,
    ) {
        let mut arena = TermArena::new();
        let two = arena.insert(Term::Two);
        let squash_two = arena.insert(Term::Squash { ty: two });
        let squash_to_two = arena.insert(Term::Pi {
            domain: squash_two,
            codomain: two,
        });
        let two_to_two = arena.insert(Term::Pi {
            domain: two,
            codomain: two,
        });
        let var0 = arena.insert(Term::Variable(0));
        let choose_const = arena.insert(Term::Constant {
            declaration: 0,
            levels: Vec::new(),
        });
        let choose_app = arena.insert(Term::Apply {
            function: choose_const,
            argument: var0,
        });
        let uses_choose_body = arena.insert(Term::Lambda {
            domain: squash_two,
            body: choose_app,
        });
        let pure_id_body = arena.insert(Term::Lambda {
            domain: two,
            body: var0,
        });
        let declarations = vec![
            Declaration::assumption(0, squash_to_two),
            Declaration::definition(0, squash_to_two, uses_choose_body),
            Declaration::definition(0, two_to_two, pure_id_body),
        ]
        .into_boxed_slice();
        let package_identity = semantic_vocabulary::PackageKeyIdentity::from_digest([0x33; 32]);
        let choose_identity = sample_assumption_identity("choose", 0x11);
        let exports = NamedMathematicalExports {
            arena,
            declarations,
            assumptions: vec![NamedMathematicalAssumptionRow {
                declaration_index: 0,
                identity: choose_identity.clone(),
            }]
            .into_boxed_slice(),
            roots: vec![
                NamedMathematicalExportRoot {
                    package_identity,
                    module_path: Box::from("lib.omg"),
                    canonical_name: Box::from("pure_id"),
                    source_content_digest: [0x22; 32],
                    declaration_index: 2,
                    assumption_indices: Box::new([]),
                },
                NamedMathematicalExportRoot {
                    package_identity,
                    module_path: Box::from("lib.omg"),
                    canonical_name: Box::from("uses_choose"),
                    source_content_digest: [0x23; 32],
                    declaration_index: 1,
                    assumption_indices: Box::new([0]),
                },
            ]
            .into_boxed_slice(),
        };
        (exports, choose_identity, package_identity)
    }

    fn expected_two_to_two() -> ExpectedMathematicalStatement {
        let mut arena = TermArena::new();
        let two = arena.insert(Term::Two);
        let ty = arena.insert(Term::Pi {
            domain: two,
            codomain: two,
        });
        ExpectedMathematicalStatement::Term { arena, ty }
    }

    fn expected_squash_to_two() -> ExpectedMathematicalStatement {
        let mut arena = TermArena::new();
        let two = arena.insert(Term::Two);
        let squash = arena.insert(Term::Squash { ty: two });
        let ty = arena.insert(Term::Pi {
            domain: squash,
            codomain: two,
        });
        ExpectedMathematicalStatement::Term { arena, ty }
    }

    #[test]
    fn independent_receiver_verifies_roots_and_enforces_per_root_grants() {
        let (exports, choose_id, pkg) = sample_exports();
        let wire = encode_named_mathematical_exports(&exports).unwrap();
        let decoded = decode_named_mathematical_exports(&wire).unwrap();

        // 1. Accepting `pure_id` requires NO grant for `choose`, even though
        //    `uses_choose` in the same artifact depends on `choose`.
        let verified_pure = verify_named_mathematical_exports(
            &decoded,
            &[ExpectedMathematicalExport {
                package_identity: pkg,
                module_path: Box::from("lib.omg"),
                canonical_name: Box::from("pure_id"),
                expected_level_arity: 0,
                expected_statement: expected_two_to_two(),
                allowed_assumptions: Box::new([]),
            }],
            &mut Budget::default(),
        )
        .expect("ungranted assumption used only by another root must not reject pure_id");
        assert_eq!(verified_pure.roots.len(), 1);
        assert!(verified_pure.roots[0].assumptions.is_empty());

        // 2. Requesting `uses_choose` without granting `choose` fails closed.
        let ungranted = verify_named_mathematical_exports(
            &decoded,
            &[ExpectedMathematicalExport {
                package_identity: pkg,
                module_path: Box::from("lib.omg"),
                canonical_name: Box::from("uses_choose"),
                expected_level_arity: 0,
                expected_statement: expected_squash_to_two(),
                allowed_assumptions: Box::new([]),
            }],
            &mut Budget::default(),
        )
        .expect_err("ungranted assumption must fail closed");
        assert!(
            matches!(
                ungranted,
                NamedMathematicalExportVerificationError::UngrantedAssumptions { .. }
            ),
            "{ungranted:?}"
        );

        // 3. Granting `choose` specifically to `uses_choose` admits both roots.
        let verified_both = verify_named_mathematical_exports(
            &decoded,
            &[
                ExpectedMathematicalExport {
                    package_identity: pkg,
                    module_path: Box::from("lib.omg"),
                    canonical_name: Box::from("pure_id"),
                    expected_level_arity: 0,
                    expected_statement: expected_two_to_two(),
                    allowed_assumptions: Box::new([]),
                },
                ExpectedMathematicalExport {
                    package_identity: pkg,
                    module_path: Box::from("lib.omg"),
                    canonical_name: Box::from("uses_choose"),
                    expected_level_arity: 0,
                    expected_statement: expected_squash_to_two(),
                    allowed_assumptions: Box::new([choose_id.clone()]),
                },
            ],
            &mut Budget::default(),
        )
        .unwrap();
        assert_eq!(verified_both.roots.len(), 2);
        assert_eq!(verified_both.roots[1].assumptions.as_ref(), &[choose_id]);
    }

    #[test]
    fn rejects_forged_stripped_assumption_metadata_and_statement_mismatch() {
        let (mut forged, choose_id, pkg) = sample_exports();
        // Strip the stored assumption index from `uses_choose` even though its
        // body still calls `choose`.
        forged.roots[1].assumption_indices = Box::new([]);
        let wire = encode_named_mathematical_exports(&forged).unwrap();
        let decoded = decode_named_mathematical_exports(&wire).unwrap();

        let refusal = verify_named_mathematical_exports(
            &decoded,
            &[ExpectedMathematicalExport {
                package_identity: pkg,
                module_path: Box::from("lib.omg"),
                canonical_name: Box::from("uses_choose"),
                expected_level_arity: 0,
                expected_statement: expected_squash_to_two(),
                allowed_assumptions: Box::new([choose_id]),
            }],
            &mut Budget::default(),
        )
        .expect_err("forged stripped assumption table must be rejected");
        assert!(
            matches!(
                refusal,
                NamedMathematicalExportVerificationError::AssumptionClosureMismatch { .. }
            ),
            "{refusal:?}"
        );

        // Wrong expected statement fails closed.
        let (valid, _, pkg) = sample_exports();
        let statement_err = verify_named_mathematical_exports(
            &valid,
            &[ExpectedMathematicalExport {
                package_identity: pkg,
                module_path: Box::from("lib.omg"),
                canonical_name: Box::from("pure_id"),
                expected_level_arity: 0,
                expected_statement: expected_squash_to_two(),
                allowed_assumptions: Box::new([]),
            }],
            &mut Budget::default(),
        )
        .expect_err("wrong expected statement must fail closed");
        assert!(
            matches!(
                statement_err,
                NamedMathematicalExportVerificationError::StatementMismatch { .. }
            ),
            "{statement_err:?}"
        );

        // Wrong level arity fails closed.
        let arity_err = verify_named_mathematical_exports(
            &valid,
            &[ExpectedMathematicalExport {
                package_identity: pkg,
                module_path: Box::from("lib.omg"),
                canonical_name: Box::from("pure_id"),
                expected_level_arity: 1,
                expected_statement: expected_two_to_two(),
                allowed_assumptions: Box::new([]),
            }],
            &mut Budget::default(),
        )
        .expect_err("wrong level arity must fail closed");
        assert!(
            matches!(
                arity_err,
                NamedMathematicalExportVerificationError::LevelArityMismatch { .. }
            ),
            "{arity_err:?}"
        );
    }

    #[test]
    fn rejects_ill_typed_signature_and_exhausted_kernel_budget() {
        let mut arena = TermArena::new();
        let two = arena.insert(Term::Two);
        let zero = arena.insert(Term::TwoZero);
        let type0 = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        // Ill-typed definition: `TwoZero : Type 0`.
        let ill_typed = NamedMathematicalExports {
            arena,
            declarations: vec![Declaration::definition(0, type0, zero)].into_boxed_slice(),
            assumptions: Box::new([]),
            roots: vec![NamedMathematicalExportRoot {
                package_identity: None,
                module_path: Box::from("bad.omg"),
                canonical_name: Box::from("bad_def"),
                source_content_digest: [0x44; 32],
                declaration_index: 0,
                assumption_indices: Box::new([]),
            }]
            .into_boxed_slice(),
        };
        let wire = encode_named_mathematical_exports(&ill_typed).unwrap();
        let decoded = decode_named_mathematical_exports(&wire)
            .expect("decode checks canonical shape only, without kernel replay");
        let refusal = verify_named_mathematical_exports(
            &decoded,
            &[ExpectedMathematicalExport {
                package_identity: None,
                module_path: Box::from("bad.omg"),
                canonical_name: Box::from("bad_def"),
                expected_level_arity: 0,
                expected_statement: ExpectedMathematicalStatement::Term {
                    arena: {
                        let mut a = TermArena::new();
                        let _ = a.insert(Term::Two);
                        a
                    },
                    ty: two,
                },
                allowed_assumptions: Box::new([]),
            }],
            &mut Budget::default(),
        )
        .expect_err("ill-typed signature must fail fresh-kernel verification");
        assert!(
            matches!(
                refusal,
                NamedMathematicalExportVerificationError::KernelSignature(_)
            ),
            "{refusal:?}"
        );

        // Exhausted kernel budget fails closed even on a valid definition that
        // requires at least one conversion/delta step.
        let mut step_arena = TermArena::new();
        let two = step_arena.insert(Term::Two);
        let zero = step_arena.insert(Term::TwoZero);
        let type0 = step_arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        let alias_decl = Declaration::definition(0, type0, two);
        let alias_const = step_arena.insert(Term::Constant {
            declaration: 0,
            levels: Vec::new(),
        });
        let root_decl = Declaration::definition(0, alias_const, zero);
        let step_exports = NamedMathematicalExports {
            arena: step_arena,
            declarations: vec![alias_decl, root_decl].into_boxed_slice(),
            assumptions: Box::new([]),
            roots: vec![NamedMathematicalExportRoot {
                package_identity: None,
                module_path: Box::from("step.omg"),
                canonical_name: Box::from("val"),
                source_content_digest: [0x55; 32],
                declaration_index: 1,
                assumption_indices: Box::new([]),
            }]
            .into_boxed_slice(),
        };
        let mut expected_arena = TermArena::new();
        let expected_two = expected_arena.insert(Term::Two);
        let exhausted = verify_named_mathematical_exports(
            &step_exports,
            &[ExpectedMathematicalExport {
                package_identity: None,
                module_path: Box::from("step.omg"),
                canonical_name: Box::from("val"),
                expected_level_arity: 0,
                expected_statement: ExpectedMathematicalStatement::Term {
                    arena: expected_arena,
                    ty: expected_two,
                },
                allowed_assumptions: Box::new([]),
            }],
            &mut Budget::new(0),
        )
        .expect_err("zero kernel budget must fail closed on delta unfolding");
        assert!(
            matches!(
                exhausted,
                NamedMathematicalExportVerificationError::KernelSignature(_)
                    | NamedMathematicalExportVerificationError::KernelStatement { .. }
            ),
            "{exhausted:?}"
        );
    }
}
