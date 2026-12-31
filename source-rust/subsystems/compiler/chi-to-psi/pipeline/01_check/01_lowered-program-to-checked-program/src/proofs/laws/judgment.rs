// Result types, search budgets, diagnostic formatting, and carrier-key encoding for mathematical law judgments.

use super::*;

/// How many rewrite attempts one case of one law may make.
pub(super) const SEARCH_STEPS: usize = 65_536;
/// What one search for a proof may spend computing with the kernel's
/// reduction: normalizing the terms it reaches. This bounds the search. It is
/// no part of what the finished proof costs the kernel to check, which
/// [`DEFAULT_CONVERSION_STEPS`] bounds.
pub(super) const SEARCH_COMPUTING: u32 = 1 << 20;

/// One law the kernel judged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LawJudgment {
    /// The machine that states the law, as authored.
    pub machine: std::sync::Arc<str>,
    pub clause: u32,
    pub decision: MathematicalCoreDecision,
    /// The proof, its statement and the declarations they depend on.
    pub proof_evidence: Vec<u8>,
    /// Kernel conversion steps spent finding and checking the proof.
    pub conversion_steps: u32,
    /// The machine whose `ensures` clause `clause` this law proves for every
    /// value of the machine's formals. Indexed-data theorems and selected quotient
    /// laws supply these guarantees.
    pub theorem: Option<symbols::SymbolHandle>,
}

/// The signature after the kernel checked its declarations and every law.
#[derive(Debug, Clone)]
pub struct SignatureJudgment {
    pub declarations: usize,
    /// One row per data declaration, in signature order, for the Psi
    /// mathematical carrier table.
    pub carriers: Vec<DataCarrier>,
    pub laws: Vec<LawJudgment>,
    /// Compacted shared signature and per-root assumption closures for
    /// Build-selected named mathematical exports, or `None` when none were
    /// selected.
    pub named_exports: Option<terminal_check_tables::mathematics::CheckedNamedMathematicalExports>,
}

/// A data declaration's kernel type, under the source identity Psi names it by.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataCarrier {
    /// The data's source type identity text.
    pub type_identity: std::sync::Arc<str>,
    /// The carrier key the encoding specifies: a closed proof evidence record whose term
    /// and expected type are both the data's type. Its signature is the
    /// declarations up to and including the data's own, the prefix the type
    /// depends on, so the key does not change when the program adds a later
    /// declaration.
    pub carrier_key: Vec<u8>,
}

/// The carrier of every data declaration the kernel has checked, a record
/// of mathematical data and a quotient of it included.
pub(super) fn carriers(
    arena: &mut TermArena,
    declarations: &[Declaration],
    entries: &[SignatureEntry],
) -> Result<Vec<DataCarrier>, terminal_codec::CodecError> {
    let mut carriers = Vec::new();
    for (position, entry) in entries.iter().enumerate() {
        let (SignatureEntryKind::Data { type_identity, .. }
        | SignatureEntryKind::Record { type_identity, .. }
        | SignatureEntryKind::Quotient { type_identity, .. }) = &entry.kind
        else {
            continue;
        };
        let value_type = constant(arena, position as u32);
        let prefix_end = match declarations
            .get(position)
            .map(|declaration| &declaration.kind)
        {
            // A mutual inductive block lays out its type declarations,
            // recursors, and constructors contiguously; include the whole block
            // so the carrier key's signature prefix is self-contained.
            Some(proof_admission::DeclarationKind::Inductive {
                num_mutual,
                mutual_index,
                num_constructors,
                ..
            }) => {
                let base = position - *mutual_index as usize;
                base + 2 * (*num_mutual as usize) + (*num_constructors as usize)
            }
            _ => position + 1,
        };
        let proof_evidence = MathematicalProofEvidence::with_signature(
            declarations[..prefix_end].to_vec(),
            Vec::new(),
            value_type,
            value_type,
        );
        carriers.push(DataCarrier {
            type_identity: std::sync::Arc::from(type_identity.as_ref()),
            carrier_key: terminal_codec::mathematical_carrier_key(arena, &proof_evidence)?,
        });
    }
    Ok(carriers)
}

/// One law, or one case of it, the checker could not prove.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnprovedLaw {
    /// The signature declaration that states this obligation, when a law was being proved.
    pub statement_row: Option<u32>,
    pub machine: std::sync::Arc<str>,
    /// The case arm that was left unproved, else the law's `ensures` clause.
    pub site: Option<source_text::SourceSpan>,
    pub cause: UnprovedCause,
    /// What was not proved, in the program's own names. Diagnostic text only.
    pub statement: std::sync::Arc<str>,
    pub detail: std::sync::Arc<str>,
}

impl UnprovedLaw {
    #[cold]
    #[inline(never)]
    pub fn message(&self) -> String {
        [
            self.statement.as_ref(),
            ". (",
            self.cause.describe(),
            ": ",
            &self.detail,
            ")",
        ]
        .concat()
    }

    /// An exhausted budget says nothing about the law, so its diagnostic
    /// states that the program is refused without a claim that it is wrong.
    #[cold]
    #[inline(never)]
    pub fn reject_diagnostic(&self) -> diagnostics::Diagnostic {
        let (kind, message) = if self.cause.is_incomplete() {
            (
                diagnostics::CheckingRefusalKind::IncompleteLawProof,
                format!(
                    "not supported yet: {}; the checker ran out of proof budget, so the program is refused, with no claim that it is wrong",
                    self.message()
                ),
            )
        } else {
            (
                diagnostics::CheckingRefusalKind::UnprovedLaw,
                self.message(),
            )
        };
        let diagnostic = diagnostics::Diagnostic::error(message).with_refusal_kind(kind);
        match self.site {
            Some(span) => diagnostic.with_source_span(span),
            None => diagnostic,
        }
    }
}

pub(super) struct Failure {
    pub(super) case: Option<usize>,
    pub(super) cause: UnprovedCause,
    pub(super) detail: std::sync::Arc<str>,
    /// The refused argument or recursive call, when known.
    pub(super) call: Option<source_text::SourceSpan>,
}

pub(super) fn failure(case: Option<usize>, error: SearchError) -> Failure {
    let (cause, detail) = match error {
        SearchError::Budget(limit) => (
            limit.unproved_cause(),
            std::sync::Arc::from(limit.describe()),
        ),
        SearchError::NoProof => (
            UnprovedCause::NoDerivation,
            std::sync::Arc::from("no available equality proves the stated Identity"),
        ),
        // Without a written argument, retain the original mismatch diagnostic.
        // The scope is for resolving names only and can be arbitrarily large.
        SearchError::Kernel(CoreError::ArgumentTypeMismatch {
            expected, actual, ..
        }) => (
            UnprovedCause::KernelRefused,
            std::sync::Arc::from(format!(
                "mathematical kernel: ArgumentTypeMismatch {{ expected: {expected:?}, actual: {actual:?} }}"
            )),
        ),
        SearchError::Kernel(error) => (
            UnprovedCause::KernelRefused,
            std::sync::Arc::from(format!("mathematical kernel: {error:?}")),
        ),
    };
    Failure {
        case,
        cause,
        detail,
        call: None,
    }
}

/// Why a case's citations gave no evidence.
pub(super) enum Uncited {
    Search(SearchError),
    /// A cited law requires an equality the case cannot prove at the cited
    /// arguments.
    Premise,
    /// That equality is the descent of a recursive call the body wrote, at
    /// `call`, and its search ran out of budget when `spent` says so.
    Descent {
        call: source_text::SourceSpan,
        spent: Option<BudgetLimit>,
    },
}

impl Uncited {
    pub(super) fn failure(self, case: Option<usize>) -> Failure {
        match self {
            Self::Search(error) => failure(case, error),
            Self::Premise => Failure {
                case,
                cause: UnprovedCause::NoDerivation,
                detail: std::sync::Arc::from(
                    "a cited law's premise is not established at its citation",
                ),
                call: None,
            },
            Self::Descent { call, spent } => {
                let (cause, detail) = match spent {
                    Some(limit) => (
                        limit.unproved_cause(),
                        std::sync::Arc::from(limit.describe()),
                    ),
                    None => (
                        UnprovedCause::NoDerivation,
                        std::sync::Arc::from(
                            "no fact in scope at the call shows its ranked argument strictly below the law's",
                        ),
                    ),
                };
                Failure {
                    case,
                    cause,
                    detail,
                    call: Some(call),
                }
            }
        }
    }
}

pub(super) fn kernel(error: CoreError) -> Failure {
    failure(None, error.into())
}

/// The signature's verdict, and the theorems over indexed data it proved.
pub(crate) struct Judged {
    pub(crate) verdict: Result<SignatureJudgment, Vec<UnprovedLaw>>,
    /// Every proved law that is a theorem's guarantee (`LawJudgment::theorem`),
    /// also when another law is unproved. Each is checked by the kernel on
    /// its own and rests on no other law, so a machine that states it keeps
    /// its proof, and the refusal names the law that is unproved.
    pub(crate) theorems: Vec<LawJudgment>,
}

pub(super) fn script(law: &Law, case: usize) -> Option<&LawCase> {
    match &law.proof {
        LawProof::Direct(_)
        | LawProof::UnderPremises { .. }
        | LawProof::Fuel { .. }
        | LawProof::Family { .. }
        | LawProof::Integers
        | LawProof::Assumed
        | LawProof::Pointwise { .. }
        | LawProof::QuotientInduction { .. } => None,
        LawProof::Cases { cases, .. } => cases.get(case),
        LawProof::AppliedCases { cases, .. } => cases.get(case).map(|branch| &branch.script),
    }
}

pub(super) fn variable(arena: &mut TermArena, index: usize) -> TermHandle {
    arena.insert(Term::Variable(index as u32))
}

pub(super) fn constant(arena: &mut TermArena, declaration: u32) -> TermHandle {
    arena.insert(Term::Constant {
        declaration,
        levels: Vec::new(),
    })
}

fn export_refusal(name: &str, detail: impl Into<String>) -> Vec<UnprovedLaw> {
    vec![UnprovedLaw {
        statement_row: None,
        machine: std::sync::Arc::from(name),
        site: None,
        cause: UnprovedCause::KernelRefused,
        statement: std::sync::Arc::from(format!(
            "the exported mathematical definition `{name}` cannot be published"
        )),
        detail: std::sync::Arc::from(detail.into()),
    }]
}

fn quotient_scheme_assumption(
    quotients: Option<mathematical_kernel::QuotientScheme>,
    declaration_index: u32,
) -> Option<terminal_check_tables::mathematics::QuotientSchemeAssumption> {
    use terminal_check_tables::mathematics::QuotientSchemeAssumption;
    let scheme = quotients?;
    if declaration_index == scheme.quotient {
        Some(QuotientSchemeAssumption::Quotient)
    } else if declaration_index == scheme.project {
        Some(QuotientSchemeAssumption::Project)
    } else if declaration_index == scheme.set {
        Some(QuotientSchemeAssumption::Set)
    } else if declaration_index == scheme.sound {
        Some(QuotientSchemeAssumption::Sound)
    } else if declaration_index == scheme.effective {
        Some(QuotientSchemeAssumption::Effective)
    } else if declaration_index == scheme.elim {
        Some(QuotientSchemeAssumption::Elim)
    } else if declaration_index == scheme.beta {
        Some(QuotientSchemeAssumption::Beta)
    } else {
        None
    }
}

fn inductive_block_range(
    declarations: &[Declaration],
    declaration_index: usize,
) -> Result<Option<std::ops::Range<usize>>, &'static str> {
    use mathematical_kernel::DeclarationKind;
    let declaration = declarations
        .get(declaration_index)
        .ok_or("exported mathematical declaration reference is out of range")?;
    let inductive_index = match declaration.kind {
        DeclarationKind::Ordinary => return Ok(None),
        DeclarationKind::Inductive { .. } => declaration_index,
        DeclarationKind::Constructor { inductive, .. }
        | DeclarationKind::Recursor { inductive } => inductive as usize,
    };
    let inductive_declaration = declarations
        .get(inductive_index)
        .ok_or("inductive declaration reference is out of range")?;
    let DeclarationKind::Inductive {
        num_mutual,
        mutual_index,
        num_constructors,
        ..
    } = inductive_declaration.kind
    else {
        return Err("constructor or recursor does not reference an inductive declaration");
    };
    if num_mutual == 0 || mutual_index >= num_mutual {
        return Err("invalid mutual inductive block header");
    }
    let base = inductive_index
        .checked_sub(mutual_index as usize)
        .ok_or("invalid mutual inductive block base")?;
    let block_length = (num_mutual as usize)
        .checked_mul(2)
        .and_then(|doubled| doubled.checked_add(num_constructors as usize))
        .ok_or("mutual inductive block length overflow")?;
    let end = base
        .checked_add(block_length)
        .ok_or("mutual inductive block end overflow")?;
    if end > declarations.len() || declaration_index < base || declaration_index >= end {
        return Err("mutual inductive block exceeds signature bounds");
    }
    Ok(Some(base..end))
}

fn mark_term_bitset(bits: &mut [u64], slot: usize) -> bool {
    let word = slot >> 6;
    let mask = 1u64 << (slot & 63);
    let fresh = (bits[word] & mask) == 0;
    bits[word] |= mask;
    fresh
}

fn remap_term_into_arena(
    source_arena: &TermArena,
    root: TermHandle,
    old_to_new: &[u32],
    target_arena: &mut TermArena,
    memo: &mut [Option<TermHandle>],
) -> Result<TermHandle, &'static str> {
    let memo_len = memo.len();
    let slot_of = |handle: TermHandle| -> Result<usize, &'static str> {
        if !handle.is_valid() || handle.generation() != 1 {
            return Err("invalid term handle in exported mathematical declaration");
        }
        let slot = handle.arena_index() as usize;
        if slot == 0 || slot >= memo_len {
            return Err("term handle exceeds source arena bounds");
        }
        Ok(slot)
    };

    let root_slot = slot_of(root)?;
    if let Some(mapped) = memo[root_slot] {
        return Ok(mapped);
    }

    let mut stack: Vec<(TermHandle, bool)> = vec![(root, false)];
    while let Some((handle, expanded)) = stack.pop() {
        let slot = slot_of(handle)?;
        if memo[slot].is_some() {
            continue;
        }
        let term = source_arena.get(handle);
        if !expanded {
            match term {
                Term::Dummy => {
                    return Err("reachable Dummy term in exported mathematical declaration");
                }
                Term::Variable(index) => {
                    memo[slot] = Some(target_arena.insert(Term::Variable(index)));
                    continue;
                }
                Term::Sort(sort) => {
                    memo[slot] = Some(target_arena.insert(Term::Sort(sort)));
                    continue;
                }
                Term::Two => {
                    memo[slot] = Some(target_arena.insert(Term::Two));
                    continue;
                }
                Term::TwoZero => {
                    memo[slot] = Some(target_arena.insert(Term::TwoZero));
                    continue;
                }
                Term::TwoOne => {
                    memo[slot] = Some(target_arena.insert(Term::TwoOne));
                    continue;
                }
                Term::Empty => {
                    memo[slot] = Some(target_arena.insert(Term::Empty));
                    continue;
                }
                Term::Constant {
                    declaration,
                    levels,
                } => {
                    let remapped = old_to_new
                        .get(declaration as usize)
                        .copied()
                        .filter(|&new_slot| new_slot != u32::MAX)
                        .ok_or("exported mathematical term references an excluded declaration")?;
                    memo[slot] = Some(target_arena.insert(Term::Constant {
                        declaration: remapped,
                        levels,
                    }));
                    continue;
                }
                Term::Pi { domain, codomain }
                | Term::Lambda {
                    domain,
                    body: codomain,
                }
                | Term::Sigma { domain, codomain } => {
                    stack.push((handle, true));
                    stack.push((codomain, false));
                    stack.push((domain, false));
                    continue;
                }
                Term::Apply { function, argument } => {
                    stack.push((handle, true));
                    stack.push((argument, false));
                    stack.push((function, false));
                    continue;
                }
                Term::Pair { first, second } => {
                    stack.push((handle, true));
                    stack.push((second, false));
                    stack.push((first, false));
                    continue;
                }
                Term::Fst { pair } | Term::Snd { pair } => {
                    stack.push((handle, true));
                    stack.push((pair, false));
                    continue;
                }
                Term::CaseTwo {
                    motive,
                    zero_branch,
                    one_branch,
                    scrutinee,
                } => {
                    stack.push((handle, true));
                    stack.push((scrutinee, false));
                    stack.push((one_branch, false));
                    stack.push((zero_branch, false));
                    stack.push((motive, false));
                    continue;
                }
                Term::Id { ty, left, right } => {
                    stack.push((handle, true));
                    stack.push((right, false));
                    stack.push((left, false));
                    stack.push((ty, false));
                    continue;
                }
                Term::Refl { ty, value }
                | Term::SquashIntro { ty, value }
                | Term::BoxIntro { ty, value } => {
                    stack.push((handle, true));
                    stack.push((value, false));
                    stack.push((ty, false));
                    continue;
                }
                Term::IdEliminate {
                    motive,
                    base,
                    endpoint,
                    proof,
                } => {
                    stack.push((handle, true));
                    stack.push((proof, false));
                    stack.push((endpoint, false));
                    stack.push((base, false));
                    stack.push((motive, false));
                    continue;
                }
                Term::EmptyEliminate { ty, scrutinee } => {
                    stack.push((handle, true));
                    stack.push((scrutinee, false));
                    stack.push((ty, false));
                    continue;
                }
                Term::Squash { ty } | Term::Box { ty } => {
                    stack.push((handle, true));
                    stack.push((ty, false));
                    continue;
                }
                Term::SquashEliminate {
                    proposition,
                    function,
                    scrutinee,
                } => {
                    stack.push((handle, true));
                    stack.push((scrutinee, false));
                    stack.push((function, false));
                    stack.push((proposition, false));
                    continue;
                }
                Term::BoxEliminate {
                    motive,
                    body,
                    scrutinee,
                } => {
                    stack.push((handle, true));
                    stack.push((scrutinee, false));
                    stack.push((body, false));
                    stack.push((motive, false));
                    continue;
                }
            }
        }
        let lookup = |child: TermHandle| -> Result<TermHandle, &'static str> {
            let child_slot = slot_of(child)?;
            memo[child_slot].ok_or("missing memoized child term during export compaction")
        };
        let rebuilt = match term {
            Term::Dummy => {
                return Err("reachable Dummy term in exported mathematical declaration");
            }
            Term::Variable(_)
            | Term::Sort(_)
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::Empty
            | Term::Constant { .. } => {
                return Err("leaf term unexpectedly expanded during export compaction");
            }
            Term::Pi { domain, codomain } => Term::Pi {
                domain: lookup(domain)?,
                codomain: lookup(codomain)?,
            },
            Term::Lambda { domain, body } => Term::Lambda {
                domain: lookup(domain)?,
                body: lookup(body)?,
            },
            Term::Apply { function, argument } => Term::Apply {
                function: lookup(function)?,
                argument: lookup(argument)?,
            },
            Term::Sigma { domain, codomain } => Term::Sigma {
                domain: lookup(domain)?,
                codomain: lookup(codomain)?,
            },
            Term::Pair { first, second } => Term::Pair {
                first: lookup(first)?,
                second: lookup(second)?,
            },
            Term::Fst { pair } => Term::Fst {
                pair: lookup(pair)?,
            },
            Term::Snd { pair } => Term::Snd {
                pair: lookup(pair)?,
            },
            Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            } => Term::CaseTwo {
                motive: lookup(motive)?,
                zero_branch: lookup(zero_branch)?,
                one_branch: lookup(one_branch)?,
                scrutinee: lookup(scrutinee)?,
            },
            Term::Id { ty, left, right } => Term::Id {
                ty: lookup(ty)?,
                left: lookup(left)?,
                right: lookup(right)?,
            },
            Term::Refl { ty, value } => Term::Refl {
                ty: lookup(ty)?,
                value: lookup(value)?,
            },
            Term::IdEliminate {
                motive,
                base,
                endpoint,
                proof,
            } => Term::IdEliminate {
                motive: lookup(motive)?,
                base: lookup(base)?,
                endpoint: lookup(endpoint)?,
                proof: lookup(proof)?,
            },
            Term::EmptyEliminate { ty, scrutinee } => Term::EmptyEliminate {
                ty: lookup(ty)?,
                scrutinee: lookup(scrutinee)?,
            },
            Term::Squash { ty } => Term::Squash { ty: lookup(ty)? },
            Term::SquashIntro { ty, value } => Term::SquashIntro {
                ty: lookup(ty)?,
                value: lookup(value)?,
            },
            Term::SquashEliminate {
                proposition,
                function,
                scrutinee,
            } => Term::SquashEliminate {
                proposition: lookup(proposition)?,
                function: lookup(function)?,
                scrutinee: lookup(scrutinee)?,
            },
            Term::Box { ty } => Term::Box { ty: lookup(ty)? },
            Term::BoxIntro { ty, value } => Term::BoxIntro {
                ty: lookup(ty)?,
                value: lookup(value)?,
            },
            Term::BoxEliminate {
                motive,
                body,
                scrutinee,
            } => Term::BoxEliminate {
                motive: lookup(motive)?,
                body: lookup(body)?,
                scrutinee: lookup(scrutinee)?,
            },
        };
        memo[slot] = Some(target_arena.insert(rebuilt));
    }
    memo[root_slot].ok_or("failed to remap exported mathematical term")
}

/// Compacts the exact transitive declaration closure of `selected_exports` into
/// one shared `TermArena` + dependency-ordered `Box<[Declaration]>`, re-checks
/// that compacted signature in a fresh kernel context, and computes exact
/// conversion-independent per-root assumption closures with trust identities.
///
/// Zero-overhead fast path: returns `Ok(None)` immediately when
/// `selected_exports` is empty.
pub(super) fn build_named_exports(
    source_arena: &TermArena,
    declarations: &[Declaration],
    entries: &[SignatureEntry],
    quotients: Option<mathematical_kernel::QuotientScheme>,
    selected_exports: &[terminal_check_tables::mathematics::SelectedMathematicalExport],
    assumption_identities: &[(u32, terminal_check_tables::mathematics::AssumptionIdentity)],
) -> Result<
    Option<terminal_check_tables::mathematics::CheckedNamedMathematicalExports>,
    Vec<UnprovedLaw>,
> {
    use mathematical_kernel::DeclarationKind;
    use terminal_check_tables::mathematics::{
        AssumptionIdentity, CheckedNamedMathematicalExports, ExportedAssumptionRow,
        ExportedMathematicalRoot,
    };

    if selected_exports.is_empty() {
        return Ok(None);
    }

    let mut included = vec![false; declarations.len()];
    let mut declaration_stack: Vec<usize> = Vec::with_capacity(selected_exports.len());
    for export in selected_exports {
        let Some(declaration) = declarations.get(export.declaration_index) else {
            return Err(export_refusal(
                &export.canonical_name,
                "selected mathematical export declaration index is out of range",
            ));
        };
        if declaration.body.is_none() || !matches!(declaration.kind, DeclarationKind::Ordinary) {
            return Err(export_refusal(
                &export.canonical_name,
                "selected mathematical export lacks a transparent kernel definition body",
            ));
        }
        let matches_entry = entries
            .get(export.declaration_index)
            .is_some_and(|entry| match &entry.kind {
                SignatureEntryKind::Function { machine, .. } => *machine == export.symbol,
                SignatureEntryKind::Data { .. }
                | SignatureEntryKind::Record { .. }
                | SignatureEntryKind::Boolean
                | SignatureEntryKind::TypeParameter { .. }
                | SignatureEntryKind::FunctionType
                | SignatureEntryKind::GenericData { .. }
                | SignatureEntryKind::Constructor { .. }
                | SignatureEntryKind::Encoding { .. }
                | SignatureEntryKind::Statement { .. }
                | SignatureEntryKind::BodyGuarantee { .. }
                | SignatureEntryKind::Proof { .. }
                | SignatureEntryKind::Assumption { .. }
                | SignatureEntryKind::Scheme
                | SignatureEntryKind::Quotient { .. } => false,
            });
        if !matches_entry {
            return Err(export_refusal(
                &export.canonical_name,
                "selected mathematical export does not match its signature entry",
            ));
        }
        if !included[export.declaration_index] {
            included[export.declaration_index] = true;
            declaration_stack.push(export.declaration_index);
        }
    }

    let mut seen_terms = vec![0u64; (source_arena.len() + 65) / 64];
    let mut term_stack: Vec<TermHandle> = Vec::new();
    while let Some(declaration_index) = declaration_stack.pop() {
        let entry_name = entries
            .get(declaration_index)
            .map_or("?", |entry| entry.name.as_ref());
        if let Some(block_range) = inductive_block_range(declarations, declaration_index)
            .map_err(|detail| export_refusal(entry_name, detail))?
        {
            for member_index in block_range {
                if !included[member_index] {
                    included[member_index] = true;
                    declaration_stack.push(member_index);
                }
            }
        }
        if let Some(scheme) = quotients
            && let Ok(slot) = u32::try_from(declaration_index)
            && scheme.contains(slot)
        {
            let start = scheme.is_set as usize;
            let end = start + mathematical_kernel::QuotientScheme::COUNT as usize;
            if end > declarations.len() {
                return Err(export_refusal(
                    entry_name,
                    "quotient scheme exceeds signature bounds",
                ));
            }
            for (scheme_slot, is_included) in included.iter_mut().enumerate().take(end).skip(start)
            {
                if !*is_included {
                    *is_included = true;
                    declaration_stack.push(scheme_slot);
                }
            }
        }
        let declaration = &declarations[declaration_index];
        term_stack.push(declaration.ty);
        if let Some(body) = declaration.body {
            term_stack.push(body);
        }
        while let Some(handle) = term_stack.pop() {
            if !handle.is_valid() || handle.generation() != 1 {
                return Err(export_refusal(
                    entry_name,
                    "exported mathematical declaration contains an invalid term handle",
                ));
            }
            let slot = handle.arena_index() as usize;
            if slot == 0 || slot > source_arena.len() {
                return Err(export_refusal(
                    entry_name,
                    "exported mathematical declaration contains an out-of-range term handle",
                ));
            }
            if !mark_term_bitset(&mut seen_terms, slot) {
                continue;
            }
            let node = source_arena.get(handle);
            match node {
                Term::Dummy => {
                    return Err(export_refusal(
                        entry_name,
                        "exported mathematical declaration contains a Dummy term",
                    ));
                }
                Term::Constant {
                    declaration: target_declaration,
                    ..
                } => {
                    let target_index = target_declaration as usize;
                    if target_index >= declarations.len() {
                        return Err(export_refusal(
                            entry_name,
                            "exported mathematical declaration references an unresolved dependency",
                        ));
                    }
                    if !included[target_index] {
                        included[target_index] = true;
                        declaration_stack.push(target_index);
                    }
                }
                Term::Variable(_)
                | Term::Sort(_)
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::Empty => {}
                Term::Pi { domain, codomain } | Term::Sigma { domain, codomain } => {
                    term_stack.push(domain);
                    term_stack.push(codomain);
                }
                Term::Lambda { domain, body } => {
                    term_stack.push(domain);
                    term_stack.push(body);
                }
                Term::Apply { function, argument } => {
                    term_stack.push(function);
                    term_stack.push(argument);
                }
                Term::Pair { first, second } => {
                    term_stack.push(first);
                    term_stack.push(second);
                }
                Term::Fst { pair } | Term::Snd { pair } => {
                    term_stack.push(pair);
                }
                Term::CaseTwo {
                    motive,
                    zero_branch,
                    one_branch,
                    scrutinee,
                } => {
                    term_stack.push(motive);
                    term_stack.push(zero_branch);
                    term_stack.push(one_branch);
                    term_stack.push(scrutinee);
                }
                Term::Id { ty, left, right } => {
                    term_stack.push(ty);
                    term_stack.push(left);
                    term_stack.push(right);
                }
                Term::Refl { ty, value } => {
                    term_stack.push(ty);
                    term_stack.push(value);
                }
                Term::IdEliminate {
                    motive,
                    base,
                    endpoint,
                    proof,
                } => {
                    term_stack.push(motive);
                    term_stack.push(base);
                    term_stack.push(endpoint);
                    term_stack.push(proof);
                }
                Term::EmptyEliminate { ty, scrutinee } => {
                    term_stack.push(ty);
                    term_stack.push(scrutinee);
                }
                Term::Squash { ty } | Term::Box { ty } => {
                    term_stack.push(ty);
                }
                Term::SquashIntro { ty, value } | Term::BoxIntro { ty, value } => {
                    term_stack.push(ty);
                    term_stack.push(value);
                }
                Term::SquashEliminate {
                    proposition,
                    function,
                    scrutinee,
                } => {
                    term_stack.push(proposition);
                    term_stack.push(function);
                    term_stack.push(scrutinee);
                }
                Term::BoxEliminate {
                    motive,
                    body,
                    scrutinee,
                } => {
                    term_stack.push(motive);
                    term_stack.push(body);
                    term_stack.push(scrutinee);
                }
            }
        }
    }

    let kept_old_indices: Vec<usize> = (0..declarations.len())
        .filter(|&index| included[index])
        .collect();
    let mut old_to_new: Vec<u32> = vec![u32::MAX; declarations.len()];
    for (new_index, &old_index) in kept_old_indices.iter().enumerate() {
        let mapped = u32::try_from(new_index).map_err(|_| {
            export_refusal(
                "",
                "compacted mathematical export signature exceeds u32 declaration limit",
            )
        })?;
        old_to_new[old_index] = mapped;
    }

    let mut compacted_arena = TermArena::new();
    let mut term_memo: Vec<Option<TermHandle>> = vec![None; source_arena.len() + 1];
    let mut compacted_declarations: Vec<Declaration> = Vec::with_capacity(kept_old_indices.len());
    for &old_index in &kept_old_indices {
        let entry_name = entries
            .get(old_index)
            .map_or("?", |entry| entry.name.as_ref());
        let declaration = &declarations[old_index];
        let remapped_ty = remap_term_into_arena(
            source_arena,
            declaration.ty,
            &old_to_new,
            &mut compacted_arena,
            &mut term_memo,
        )
        .map_err(|detail| export_refusal(entry_name, detail))?;
        let remapped_body = match declaration.body {
            Some(body) => Some(
                remap_term_into_arena(
                    source_arena,
                    body,
                    &old_to_new,
                    &mut compacted_arena,
                    &mut term_memo,
                )
                .map_err(|detail| export_refusal(entry_name, detail))?,
            ),
            None => None,
        };
        let remap_inductive = |inductive: u32| -> Result<u32, Vec<UnprovedLaw>> {
            old_to_new
                .get(inductive as usize)
                .copied()
                .filter(|&slot| slot != u32::MAX)
                .ok_or_else(|| {
                    export_refusal(
                        entry_name,
                        "exported inductive declaration lost its remapped owner",
                    )
                })
        };
        let remapped_kind = match declaration.kind {
            DeclarationKind::Ordinary => DeclarationKind::Ordinary,
            DeclarationKind::Inductive {
                num_mutual,
                mutual_index,
                num_params,
                num_constructors,
            } => DeclarationKind::Inductive {
                num_mutual,
                mutual_index,
                num_params,
                num_constructors,
            },
            DeclarationKind::Constructor {
                inductive,
                constructor_index,
            } => DeclarationKind::Constructor {
                inductive: remap_inductive(inductive)?,
                constructor_index,
            },
            DeclarationKind::Recursor { inductive } => DeclarationKind::Recursor {
                inductive: remap_inductive(inductive)?,
            },
        };
        compacted_declarations.push(Declaration {
            level_arity: declaration.level_arity,
            ty: remapped_ty,
            body: remapped_body,
            kind: remapped_kind,
        });
    }

    if let Some(scheme) = quotients
        && included.get(scheme.is_set as usize).copied() == Some(true)
    {
        let remapped_base = old_to_new[scheme.is_set as usize];
        let remapped_scheme = mathematical_kernel::QuotientScheme::at(remapped_base)
            .filter(|candidate| candidate.verify(&mut compacted_arena, &compacted_declarations));
        if remapped_scheme.is_none() {
            return Err(export_refusal(
                "quotient",
                "compacted quotient scheme handles failed verification",
            ));
        }
    }

    let compacted_steps =
        DEFAULT_CONVERSION_STEPS.saturating_mul(compacted_declarations.len() as u32 + 1);
    let compacted_checked = check_signature_with_attribution(
        &mut compacted_arena,
        &compacted_declarations,
        &mut Budget::new(compacted_steps),
    )
    .map_err(|refused| {
        let old_index = kept_old_indices.get(refused.declaration).copied();
        let name = old_index
            .and_then(|index| entries.get(index))
            .map_or("?", |entry| entry.name.as_ref());
        let Failure { cause, detail, .. } = kernel(refused.error);
        vec![UnprovedLaw {
            statement_row: None,
            machine: std::sync::Arc::from(name),
            site: None,
            cause,
            statement: std::sync::Arc::from(format!(
                "the compacted exported mathematical declaration `{name}` failed kernel checking"
            )),
            detail,
        }]
    })?;

    let mut assumptions: Vec<ExportedAssumptionRow> = Vec::new();
    for (new_index, declaration) in compacted_declarations.iter().enumerate() {
        if !declaration.is_assumption() {
            continue;
        }
        let old_index = kept_old_indices[new_index];
        let old_slot = u32::try_from(old_index)
            .map_err(|_| export_refusal("", "exported assumption index exceeds u32 limit"))?;
        let identity = if let Ok(found) =
            assumption_identities.binary_search_by_key(&old_slot, |&(slot, _)| slot)
        {
            assumption_identities[found].1.clone()
        } else if let Some(member) = quotient_scheme_assumption(quotients, old_slot) {
            AssumptionIdentity::QuotientScheme(member)
        } else {
            let name = entries
                .get(old_index)
                .map_or("?", |entry| entry.name.as_ref());
            return Err(export_refusal(
                name,
                "exported mathematical definition depends on an assumption without a verified trust identity",
            ));
        };
        assumptions.push(ExportedAssumptionRow {
            declaration_index: new_index as u32,
            identity,
        });
    }

    let mut roots: Vec<ExportedMathematicalRoot> = Vec::with_capacity(selected_exports.len());
    for export in selected_exports {
        let remapped_declaration_index = old_to_new[export.declaration_index];
        if remapped_declaration_index == u32::MAX {
            return Err(export_refusal(
                &export.canonical_name,
                "selected mathematical export was dropped during signature compaction",
            ));
        }
        let closure_indices = mathematical_kernel::assumption_closure(
            &compacted_arena,
            &compacted_checked,
            &[remapped_declaration_index],
        );
        let mut assumption_closure = Vec::with_capacity(closure_indices.len());
        for assumption_declaration in closure_indices {
            let row_index = assumptions
                .binary_search_by_key(&assumption_declaration, |row| row.declaration_index)
                .map_err(|_| {
                    export_refusal(
                        &export.canonical_name,
                        "exported mathematical root assumption closure referenced an unattributed assumption",
                    )
                })?;
            assumption_closure.push(assumptions[row_index].clone());
        }
        roots.push(ExportedMathematicalRoot {
            package_identity: export.package_identity,
            module_path: export.module_path.clone(),
            canonical_name: export.canonical_name.clone(),
            source_content_digest: export.source_content_digest,
            declaration_index: remapped_declaration_index,
            assumption_closure: assumption_closure.into_boxed_slice(),
        });
    }

    roots.sort_by(|left, right| {
        (
            left.package_identity,
            left.module_path.as_ref(),
            left.canonical_name.as_ref(),
        )
            .cmp(&(
                right.package_identity,
                right.module_path.as_ref(),
                right.canonical_name.as_ref(),
            ))
    });
    for pair in roots.windows(2) {
        if (
            pair[0].package_identity,
            pair[0].module_path.as_ref(),
            pair[0].canonical_name.as_ref(),
        ) == (
            pair[1].package_identity,
            pair[1].module_path.as_ref(),
            pair[1].canonical_name.as_ref(),
        ) {
            return Err(export_refusal(
                &pair[0].canonical_name,
                "duplicate canonical root identity in selected mathematical exports",
            ));
        }
    }

    Ok(Some(CheckedNamedMathematicalExports {
        arena: compacted_arena,
        declarations: compacted_declarations.into_boxed_slice(),
        assumptions: assumptions.into_boxed_slice(),
        roots: roots.into_boxed_slice(),
    }))
}
