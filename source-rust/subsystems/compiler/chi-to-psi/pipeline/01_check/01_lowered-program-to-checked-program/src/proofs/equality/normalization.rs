// Classifies kernel signature declarations (`Definitions`), derives constructor
// disjointness (`absurd`) and injectivity, and normalizes terms while keeping
// unapplied functions-by-cases folded.

use super::*;

/// How a constant of the signature takes part in normalization.
#[derive(Clone)]
pub(super) enum Definition {
    /// No body, a type, or a part of a data's encoding: the constant stays
    /// as written.
    Opaque,
    /// A case of the data at entry `data`. It stays as written, and a
    /// function by cases computes on it once it has all `arity` fields.
    Constructor { data: u32, case: u32, arity: u32 },
    /// A function defined by cases on one argument. It computes only when
    /// that argument is a case, so everywhere else its application stays
    /// folded. `induction` is the entry of the data's induction principle.
    Recursion {
        cases: FunctionCases,
        induction: u32,
    },
    /// Any other body: an abbreviation, unfolded where it is met.
    Abbreviation,
    /// A hoisted quotient lift or projection wrapper (`scheme.lift`,
    /// `scheme.project`, or `::lift_level_0`). Kept folded across Pass 1
    /// (`FoldAll`) and Pass 2 (`FoldQuotientWrappers`) so equational rewrites
    /// treat multi-argument lifted quotient operations as clean non-dependent
    /// heads without duplicating arguments inside dependent `respects` proofs,
    /// and unfolded in `lift_points` and Pass 3 (`UnfoldAll`) to expose
    /// `scheme.lift(..., scheme.project(...))` beta-redexes.
    QuotientWrapper,
    /// The kernel reduces recursors of generic and mutually recursive data
    /// on their own constructors, with the supplied universe parameters.
    KernelEncoding,
}

/// Which non-recursive definitions [`Definitions::get`] temporarily treats as
/// opaque during [`prove_licensed`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum UnfoldingMode {
    /// Pass 1: fold both user abbreviations and quotient wrappers.
    FoldAll,
    /// Pass 2: unfold user abbreviations while keeping quotient wrappers folded.
    FoldQuotientWrappers,
    /// Pass 3: fold user abbreviations while unfolding quotient wrappers so
    /// `QUOTIENT_LIFT` beta-redexes reduce without unfolding representative
    /// constructors like `sum_representative` / `product_representative`.
    FoldAbbreviations,
    /// Default / Pass 4: unfold both user abbreviations and quotient wrappers.
    UnfoldAll,
}

pub(crate) fn spine(arena: &TermArena, term: TermHandle) -> (TermHandle, Vec<TermHandle>) {
    let mut head = term;
    let mut arguments = Vec::new();
    while let Term::Apply { function, argument } = arena.get(head) {
        arguments.push(argument);
        head = function;
    }
    arguments.reverse();
    (head, arguments)
}

fn spine_head(arena: &TermArena, mut term: TermHandle) -> TermHandle {
    while let Term::Apply { function, .. } = arena.get(term) {
        term = function;
    }
    term
}

/// What each declaration of a signature is to the normalizer, and the shape
/// of each data declaration by its entry.
pub(crate) struct Definitions(
    pub(super) Vec<Definition>,
    pub(super) Vec<(u32, PlainData)>,
    /// Current unfolding mode toggled across the passes of [`prove_licensed`].
    pub(super) std::cell::Cell<UnfoldingMode>,
    /// Whether any entry in `self.0` is `Definition::Abbreviation`.
    pub(super) bool,
    /// Whether any entry in `self.0` is `Definition::QuotientWrapper`.
    pub(super) bool,
    /// Quotient scheme declarations when the signature declares a quotient.
    pub(super) Option<proof_admission::QuotientScheme>,
    /// Signature entry indices with `SignatureEntryKind::Quotient`.
    pub(super) Vec<u32>,
);

impl Definitions {
    /// An identity signature uses ordinary definitions and kernel-declared
    /// inductive types. Compute their recursors on known constructors.
    pub(crate) fn plain(context: &Context) -> Self {
        let mut has_abbreviation = false;
        let defs = context
            .signature()
            .declarations()
            .iter()
            .map(|declaration| match declaration.kind {
                proof_admission::DeclarationKind::Recursor { .. } => Definition::KernelEncoding,
                _ if declaration.body.is_some() => {
                    has_abbreviation = true;
                    Definition::Abbreviation
                }
                proof_admission::DeclarationKind::Ordinary
                | proof_admission::DeclarationKind::Inductive { .. }
                | proof_admission::DeclarationKind::Constructor { .. } => Definition::Opaque,
            })
            .collect();
        Self(
            defs,
            Vec::new(),
            std::cell::Cell::new(UnfoldingMode::UnfoldAll),
            has_abbreviation,
            false,
            None,
            Vec::new(),
        )
    }

    /// The compilation's mathematical signature, as stage 05 described each
    /// entry. Nothing is read off the shape of a term, except that quotient
    /// lift/projection wrappers are marked `QuotientWrapper` so `lift_points`
    /// and Pass 3 expose `QUOTIENT_LIFT` redexes while Passes 1 and 2 keep
    /// lifted operations folded as clean non-dependent heads.
    pub(crate) fn of_signature(
        arena: &TermArena,
        declarations: &[proof_admission::Declaration],
        entries: &[SignatureEntry],
        quotients: Option<proof_admission::QuotientScheme>,
    ) -> Self {
        let shape = |data: u32| match entries.get(data as usize).map(|entry| &entry.kind) {
            Some(SignatureEntryKind::Data { shape, .. }) => Some(shape),
            _ => None,
        };
        let mut has_abbreviation = false;
        let mut has_quotient_wrapper = false;
        let mut quotient_types = Vec::new();
        let mut defs: Vec<Definition> = Vec::with_capacity(entries.len());
        for (index, entry) in entries.iter().enumerate() {
            if matches!(entry.kind, SignatureEntryKind::Quotient { .. }) {
                quotient_types.push(index as u32);
            }
            let def = match &entry.kind {
                SignatureEntryKind::Encoding { data }
                    if shape(*data).is_some_and(|shape| shape.is_mutual())
                        || matches!(
                            entries.get(*data as usize).map(|entry| &entry.kind),
                            Some(SignatureEntryKind::GenericData { .. })
                        ) =>
                {
                    Definition::KernelEncoding
                }
                SignatureEntryKind::Data { .. }
                | SignatureEntryKind::Record { .. }
                | SignatureEntryKind::Boolean
                | SignatureEntryKind::TypeParameter { .. }
                | SignatureEntryKind::FunctionType
                | SignatureEntryKind::Encoding { .. }
                | SignatureEntryKind::Scheme
                | SignatureEntryKind::GenericData { .. }
                | SignatureEntryKind::Quotient { .. }
                | SignatureEntryKind::Statement { .. }
                | SignatureEntryKind::BodyGuarantee { .. }
                | SignatureEntryKind::Proof { .. }
                | SignatureEntryKind::Assumption { .. } => Definition::Opaque,
                SignatureEntryKind::Constructor { data, case } => match shape(*data) {
                    Some(shape) => Definition::Constructor {
                        data: *data,
                        case: *case,
                        arity: shape.arity(*case as usize),
                    },
                    None => Definition::Opaque,
                },
                SignatureEntryKind::Function {
                    cases: Some(cases), ..
                } => match shape(cases.data) {
                    Some(shape) => Definition::Recursion {
                        cases: cases.clone(),
                        induction: shape.induction_entry(cases.data),
                    },
                    None => Definition::Opaque,
                },
                SignatureEntryKind::Function { cases: None, .. } => {
                    let is_quotient_wrapper = quotients.is_some_and(|scheme| {
                        declarations
                            .get(index)
                            .and_then(|decl| decl.body)
                            .is_some_and(|mut body| {
                                while let Term::Lambda { body: inner, .. } = arena.get(body) {
                                    body = inner;
                                }
                                let (head, _) = spine(arena, body);
                                matches!(
                                    arena.get(head),
                                    Term::Constant { declaration, .. }
                                        if declaration == scheme.lift
                                            || declaration == scheme.project
                                            || (matches!(
                                                defs.get(declaration as usize),
                                                Some(Definition::QuotientWrapper)
                                            ) && entries
                                                .get(declaration as usize)
                                                .is_some_and(|target| {
                                                    target.name.ends_with("::lift_level_0")
                                                }))
                                )
                            })
                    });
                    if is_quotient_wrapper {
                        has_quotient_wrapper = true;
                        Definition::QuotientWrapper
                    } else {
                        has_abbreviation = true;
                        Definition::Abbreviation
                    }
                }
            };
            defs.push(def);
        }
        Self(
            defs,
            entries
                .iter()
                .enumerate()
                .filter_map(|(entry, described)| match &described.kind {
                    SignatureEntryKind::Data { shape, .. } => Some((entry as u32, shape.clone())),
                    SignatureEntryKind::Record { .. }
                    | SignatureEntryKind::Boolean
                    | SignatureEntryKind::TypeParameter { .. }
                    | SignatureEntryKind::FunctionType
                    | SignatureEntryKind::GenericData { .. }
                    | SignatureEntryKind::Constructor { .. }
                    | SignatureEntryKind::Encoding { .. }
                    | SignatureEntryKind::Function { .. }
                    | SignatureEntryKind::Statement { .. }
                    | SignatureEntryKind::BodyGuarantee { .. }
                    | SignatureEntryKind::Proof { .. }
                    | SignatureEntryKind::Assumption { .. }
                    | SignatureEntryKind::Scheme
                    | SignatureEntryKind::Quotient { .. } => None,
                })
                .collect(),
            std::cell::Cell::new(UnfoldingMode::UnfoldAll),
            has_abbreviation,
            has_quotient_wrapper,
            quotients,
            quotient_types,
        )
    }

    pub(super) fn get(&self, declaration: u32) -> &Definition {
        match self.0.get(declaration as usize) {
            Some(Definition::Abbreviation)
                if matches!(
                    self.2.get(),
                    UnfoldingMode::FoldAll | UnfoldingMode::FoldAbbreviations
                ) =>
            {
                &Definition::Opaque
            }
            Some(Definition::QuotientWrapper)
                if matches!(
                    self.2.get(),
                    UnfoldingMode::FoldAll | UnfoldingMode::FoldQuotientWrappers
                ) =>
            {
                &Definition::Opaque
            }
            Some(definition) => definition,
            None => &Definition::Opaque,
        }
    }

    pub(super) fn abbreviates(&self) -> bool {
        self.3
    }

    pub(super) fn has_quotient_wrappers(&self) -> bool {
        self.4
    }

    pub(super) fn unfolding_mode(&self) -> UnfoldingMode {
        self.2.get()
    }

    pub(super) fn set_unfolding_mode(&self, mode: UnfoldingMode) {
        self.2.set(mode);
    }

    /// Whether `goal` is a `Term::Id` over a quotient carrier (`Real`, etc.),
    /// either as a named `SignatureEntryKind::Quotient` constant or an applied
    /// `scheme.quotient`.
    pub(super) fn is_quotient_equality_goal(&self, arena: &TermArena, goal: TermHandle) -> bool {
        let Term::Id { ty, .. } = arena.get(goal) else {
            return false;
        };
        let Term::Constant { declaration, .. } = arena.get(spine_head(arena, ty)) else {
            return false;
        };
        self.5.is_some_and(|scheme| declaration == scheme.quotient) || self.6.contains(&declaration)
    }

    /// Returns `citations` with `scheme.lift_beta` reduction equations removed.
    /// Passes that keep `QuotientWrapper`s folded (`FoldAll`,
    /// `FoldQuotientWrappers`) cannot apply `lift_beta` and must not normalize
    /// them (which would unfold `zero_representative`/`one_representative`).
    pub(super) fn filter_out_lift_beta(
        &self,
        arena: &TermArena,
        citations: &[TermHandle],
    ) -> Vec<TermHandle> {
        let Some(scheme) = self.5 else {
            return citations.to_vec();
        };
        citations
            .iter()
            .copied()
            .filter(|&citation| {
                !matches!(
                    arena.get(spine_head(arena, citation)),
                    Term::Constant { declaration, .. } if declaration == scheme.lift_beta
                )
            })
            .collect()
    }

    /// Whether `goal`'s computational endpoints directly reference any
    /// `Definition::Abbreviation` declaration (ignoring quotient type/relation
    /// arguments inside `scheme.project` / `scheme.lift`).
    pub(super) fn mentions_abbreviation(&self, arena: &TermArena, goal: TermHandle) -> bool {
        let mut stack = if let Term::Id { left, right, .. } = arena.get(goal) {
            vec![left, right]
        } else {
            vec![goal]
        };
        let mut visited = std::collections::HashSet::new();
        const MAX_SCAN_NODES: usize = 4096;
        while let Some(node) = stack.pop() {
            if !visited.insert(node) {
                continue;
            }
            if visited.len() > MAX_SCAN_NODES {
                return true;
            }
            if let Some(scheme) = self.5 {
                let (head, args) = spine(arena, node);
                if let Term::Constant { declaration, .. } = arena.get(head) {
                    if declaration == scheme.project && args.len() == 3 {
                        stack.push(args[2]);
                        continue;
                    }
                    if declaration == scheme.lift && args.len() >= 7 {
                        stack.push(args[6]);
                        for &extra in &args[7..] {
                            stack.push(extra);
                        }
                        continue;
                    }
                }
            }
            if let Term::Constant { declaration, .. } = arena.get(node)
                && matches!(
                    self.0.get(declaration as usize),
                    Some(Definition::Abbreviation)
                )
            {
                return true;
            }
            for child in arena.get(node).children() {
                stack.push(child);
            }
        }
        false
    }

    pub(crate) fn retains_in_whnf(&self, declaration: u32) -> bool {
        !matches!(
            self.get(declaration),
            Definition::Abbreviation | Definition::QuotientWrapper | Definition::KernelEncoding
        )
    }

    pub(super) fn data_shape(&self, data: u32) -> Option<&PlainData> {
        self.1
            .binary_search_by_key(&data, |&(entry, _)| entry)
            .ok()
            .map(|position| &self.1[position].1)
    }

    /// The case and fields of a term that is a case of `data` applied to
    /// all of its fields.
    pub(super) fn constructed(
        &self,
        arena: &TermArena,
        data: u32,
        term: TermHandle,
    ) -> Option<(usize, Vec<TermHandle>)> {
        let (head, arguments) = spine(arena, term);
        let Term::Constant { declaration, .. } = arena.get(head) else {
            return None;
        };
        match self.get(declaration) {
            Definition::Constructor {
                data: of,
                case,
                arity,
            } if *of == data && *arity as usize == arguments.len() => {
                Some((*case as usize, arguments))
            }
            Definition::Opaque
            | Definition::Constructor { .. }
            | Definition::Recursion { .. }
            | Definition::Abbreviation
            | Definition::QuotientWrapper
            | Definition::KernelEncoding => None,
        }
    }

    /// Both sides of an equality as cases of one data declaration, each
    /// applied to all of its fields.
    pub(super) fn cases(
        &self,
        arena: &TermArena,
        equality: Equality,
    ) -> Option<(
        u32,
        &PlainData,
        (usize, Vec<TermHandle>),
        (usize, Vec<TermHandle>),
    )> {
        let head = spine_head(arena, equality.from);
        let Term::Constant { declaration, .. } = arena.get(head) else {
            return None;
        };
        let Definition::Constructor { data, .. } = self.get(declaration) else {
            return None;
        };
        let data = *data;
        let shape_index = self
            .1
            .binary_search_by_key(&data, |(entry, _)| *entry)
            .ok()?;
        let (_, shape) = &self.1[shape_index];
        Some((
            data,
            shape,
            self.constructed(arena, data, equality.from)?,
            self.constructed(arena, data, equality.to)?,
        ))
    }

    /// A proof of `goal` from an equality of two different cases, which no
    /// value satisfies. A function sends the left side's case to one element
    /// of `Two` and every other case to the other, so the equality becomes
    /// an equality of those two elements, and a family of types that is
    /// inhabited at the first and is `goal` at the second carries a proof
    /// across it. `None` when the two sides are not different cases.
    pub(super) fn absurd(
        &self,
        arena: &mut TermArena,
        equality: Equality,
        goal: TermHandle,
    ) -> Option<TermHandle> {
        let (data, shape, (case, _), (other, _)) = self.cases(arena, equality)?;
        if case == other {
            return None;
        }
        let shape = shape.clone();
        let ty = arena.insert(Term::Constant {
            declaration: data,
            levels: Vec::new(),
        });
        let two = arena.insert(Term::Two);
        let (zero, one) = (arena.insert(Term::TwoZero), arena.insert(Term::TwoOne));
        let motive = arena.insert(Term::Lambda {
            domain: ty,
            body: two,
        });
        let branches: Vec<_> = (0..shape.cases())
            .map(|each| {
                let body = if each == case { zero } else { one };
                shape.branch(arena, data, motive, each, body)
            })
            .collect();
        let subject = arena.insert(Term::Variable(0));
        let selected = shape.induct(arena, data, motive, &branches, subject);
        let discriminator = arena.insert(Term::Lambda {
            domain: ty,
            body: selected,
        });
        let apply = |arena: &mut TermArena, function, argument| {
            arena.insert(Term::Apply { function, argument })
        };
        // The equality of the two sides' elements of `Two`.
        let from = shift(arena, equality.from, 0, 2);
        let left = apply(arena, discriminator, from);
        let destination = arena.insert(Term::Variable(1));
        let right = apply(arena, discriminator, destination);
        let conclusion = arena.insert(Term::Id {
            ty: two,
            left,
            right,
        });
        let value = apply(arena, discriminator, equality.from);
        let base = arena.insert(Term::Refl { ty: two, value });
        let distinct = Equality {
            carrier: two,
            from: value,
            to: apply(arena, discriminator, equality.to),
            proof: equality.eliminate(arena, conclusion, base),
        };
        // The family: an inhabited type at the first element, the goal at
        // the second.
        let universe = arena.insert(Term::Sort(proof_admission::Sort::Type(
            proof_admission::Level::Constant(0),
        )));
        let family_motive = arena.insert(Term::Lambda {
            domain: two,
            body: universe,
        });
        let inhabited = arena.insert(Term::Id {
            ty: two,
            left: zero,
            right: zero,
        });
        let goal_under = shift(arena, goal, 0, 2);
        let scrutinee = arena.insert(Term::Variable(1));
        let conclusion = arena.insert(Term::CaseTwo {
            motive: family_motive,
            zero_branch: inhabited,
            one_branch: goal_under,
            scrutinee,
        });
        let base = arena.insert(Term::Refl {
            ty: two,
            value: zero,
        });
        Some(distinct.eliminate(arena, conclusion, base))
    }

    /// What a constructor's injectivity gives from an equality of two values
    /// of one case: the equality of each pair of fields. The proof applies
    /// to both sides a function that returns that field of the case and
    /// leaves every other case as it is, so it computes to the field on
    /// each; the kernel checks that computation where the result is used.
    pub(super) fn injective(&self, arena: &mut TermArena, equality: Equality) -> Vec<Equality> {
        let Some((data, shape, (case, left), (right_case, right))) = self.cases(arena, equality)
        else {
            return Vec::new();
        };
        if right_case != case {
            return Vec::new();
        }
        let ty = arena.insert(Term::Constant {
            declaration: data,
            levels: Vec::new(),
        });
        let motive = arena.insert(Term::Lambda {
            domain: ty,
            body: ty,
        });
        let mut derived = Vec::with_capacity(left.len());
        for field in 0..shape.arity(case) {
            let branches: Vec<_> = (0..shape.cases())
                .map(|other| {
                    let body = if other == case {
                        shape.field(arena, other, field, 0)
                    } else {
                        shape.case_value(arena, data, other, 0)
                    };
                    shape.branch(arena, data, motive, other, body)
                })
                .collect();
            let subject = arena.insert(Term::Variable(0));
            let selected = shape.induct(arena, data, motive, &branches, subject);
            let projection = arena.insert(Term::Lambda {
                domain: ty,
                body: selected,
            });
            let apply = |arena: &mut TermArena, argument| {
                arena.insert(Term::Apply {
                    function: projection,
                    argument,
                })
            };
            let from = shift(arena, equality.from, 0, 2);
            let left_side = apply(arena, from);
            let destination = arena.insert(Term::Variable(1));
            let right_side = apply(arena, destination);
            let conclusion = arena.insert(Term::Id {
                ty,
                left: left_side,
                right: right_side,
            });
            let value = apply(arena, equality.from);
            let base = arena.insert(Term::Refl { ty, value });
            derived.push(Equality {
                carrier: ty,
                from: left[field as usize],
                to: right[field as usize],
                proof: equality.eliminate(arena, conclusion, base),
            });
        }
        derived
    }

    /// The definition by cases an induction's arguments start with: the
    /// induction applied to exactly the motive and branches stage 05 built
    /// that definition from, and then at least a subject.
    pub(super) fn recursion(
        &self,
        arena: &TermArena,
        induction: u32,
        arguments: &[TermHandle],
    ) -> Option<(u32, &FunctionCases)> {
        self.0.iter().enumerate().find_map(|(index, definition)| {
            let Definition::Recursion {
                cases,
                induction: of,
            } = definition
            else {
                return None;
            };
            let count = cases.branches.len();
            (*of == induction
                && arguments.len() >= count + 2
                && arena.structurally_equal(arguments[0], cases.motive)
                && cases
                    .branches
                    .iter()
                    .zip(&arguments[1..=count])
                    .all(|(&known, &given)| arena.structurally_equal(known, given)))
            .then_some((index as u32, cases))
        })
    }
    /// The non-mutual plain data declaration whose induction principle is `entry`.
    pub(super) fn plain_induction(&self, entry: u32) -> Option<(u32, &PlainData)> {
        self.1.iter().find_map(|(data, shape)| {
            (!shape.is_mutual() && shape.induction_entry(*data) == entry).then_some((*data, shape))
        })
    }
}

/// One ι-reduction step of a non-mutual plain-data induction principle applied
/// to a constructed subject (`case` with `fields`), followed by full
/// normalization of the resulting branch expression.
#[allow(clippy::too_many_arguments)]
fn step_plain_induction(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    shape: &PlainData,
    recursor: TermHandle,
    branch: TermHandle,
    case: usize,
    fields: &[TermHandle],
    extra: &[TermHandle],
    conversion: &mut Budget,
) -> Result<TermHandle, SearchError> {
    let mut applied = arena.apply_arguments(branch, fields);
    // The branch takes the recursion at each field that holds the data
    // itself, after all of the case's fields: at a field holding a
    // function to the data, the recursion at every child, `λx. rec (f x)`.
    let recursive: Vec<(TermHandle, proof_admission::PlainField)> = fields
        .iter()
        .zip(shape.fields(case))
        .filter(|(_, kind)| kind.is_recursive())
        .map(|(&field, &kind)| (field, kind))
        .collect();
    for &(field, kind) in &recursive {
        let at_field = match kind {
            proof_admission::PlainField::Function { argument, .. } => {
                let function = shift(arena, field, 0, 1);
                let bound = arena.insert(Term::Variable(0));
                let child = arena.insert(Term::Apply {
                    function,
                    argument: bound,
                });
                let recursor = shift(arena, recursor, 0, 1);
                let body = arena.insert(Term::Apply {
                    function: recursor,
                    argument: child,
                });
                arena.insert(Term::Lambda {
                    domain: argument,
                    body,
                })
            }
            proof_admission::PlainField::Recursive
            | proof_admission::PlainField::Member(_)
            | proof_admission::PlainField::Payload(_) => arena.insert(Term::Apply {
                function: recursor,
                argument: field,
            }),
        };
        applied = arena.insert(Term::Apply {
            function: applied,
            argument: at_field,
        });
    }
    let applied = arena.apply_arguments(applied, extra);
    let stepped = proof_admission::weak_head_normalize_retaining(
        arena,
        context.signature(),
        applied,
        conversion,
        &|_| true,
    )?;
    normal(arena, context, definitions, stepped, conversion)
}

/// The term after every computation the kernel can carry out, with each
/// function defined by cases left as an application wherever its argument is
/// not a case. Over a case the function computes one step: the case's branch
/// over its fields, the function itself at each field, and the other
/// arguments. Two terms the kernel converts by computation alone get one
/// normal form, and that form still shows which operations are applied to
/// what, which the search and the reordering below read. The kernel checks
/// the proof built from these forms against the original goal, so a step the
/// kernel would not take cannot make a goal provable.
pub(crate) fn normal(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    term: TermHandle,
    conversion: &mut Budget,
) -> Result<TermHandle, SearchError> {
    let signature = context.signature();
    let head = proof_admission::weak_head_normalize_retaining(
        arena,
        signature,
        term,
        conversion,
        &|declaration| {
            !matches!(
                definitions.get(declaration),
                Definition::Abbreviation | Definition::QuotientWrapper | Definition::KernelEncoding
            )
        },
    )?;
    let (function, arguments) = spine(arena, head);
    // An induction applied to the motive, branches and subject of a
    // definition by cases is that definition: its entry, and the arguments
    // with the subject back in its place. With too few arguments for that it
    // stays an induction, and its motive and branches stay as written, so
    // that it is still recognized once the rest are supplied.
    let recursion = match arena.get(function) {
        Term::Constant { declaration, .. } => definitions
            .recursion(arena, declaration, &arguments)
            .map(|(entry, cases)| (entry, cases.branches.len(), cases.subject, cases.arity)),
        Term::Dummy
        | Term::Variable(_)
        | Term::Sort(_)
        | Term::Pi { .. }
        | Term::Lambda { .. }
        | Term::Apply { .. }
        | Term::Sigma { .. }
        | Term::Pair { .. }
        | Term::Fst { .. }
        | Term::Snd { .. }
        | Term::Two
        | Term::TwoZero
        | Term::TwoOne
        | Term::CaseTwo { .. }
        | Term::Id { .. }
        | Term::Refl { .. }
        | Term::IdEliminate { .. }
        | Term::Empty
        | Term::EmptyEliminate { .. }
        | Term::Squash { .. }
        | Term::SquashIntro { .. }
        | Term::SquashEliminate { .. }
        | Term::Box { .. }
        | Term::BoxIntro { .. }
        | Term::BoxEliminate { .. } => None,
    };
    let (function, arguments) = match recursion {
        Some((entry, count, subject, arity)) if arguments.len() - count > arity as usize => {
            let constant = arena.insert(Term::Constant {
                declaration: entry,
                levels: Vec::new(),
            });
            let mut restored = arguments[count + 2..].to_vec();
            restored.insert(subject as usize, arguments[count + 1]);
            (constant, restored)
        }
        Some((_, count, ..)) => {
            let mut operands = arguments[..=count].to_vec();
            for &argument in &arguments[count + 1..] {
                operands.push(normal(arena, context, definitions, argument, conversion)?);
            }
            return Ok(arena.apply_arguments(function, &operands));
        }
        None => (function, arguments),
    };
    if let Term::Constant { declaration, .. } = arena.get(function)
        && let Some((data, shape)) = definitions.plain_induction(declaration)
        && arguments.len() >= shape.cases() + 2
    {
        let count = shape.cases();
        let subject = normal(
            arena,
            context,
            definitions,
            arguments[count + 1],
            conversion,
        )?;
        if let Some((case, fields)) = definitions.constructed(arena, data, subject) {
            let shape = shape.clone();
            let recursor = arena.apply_arguments(function, &arguments[..=count]);
            return step_plain_induction(
                arena,
                context,
                definitions,
                &shape,
                recursor,
                arguments[1 + case],
                case,
                &fields,
                &arguments[count + 2..],
                conversion,
            );
        }
    }
    if let Term::Constant { declaration, .. } = arena.get(function)
        && let Definition::Recursion { cases, induction } = definitions.get(declaration)
        && arguments.len() >= cases.arity as usize
    {
        let mut operands = Vec::with_capacity(arguments.len());
        for &argument in &arguments {
            operands.push(normal(arena, context, definitions, argument, conversion)?);
        }
        let subject = cases.subject as usize;
        let Some((case, fields)) = definitions.constructed(arena, cases.data, operands[subject])
        else {
            return Ok(arena.apply_arguments(function, &operands));
        };
        let Some(shape) = definitions.data_shape(cases.data).cloned() else {
            return Ok(arena.apply_arguments(function, &operands));
        };
        let recursor = arena.insert(Term::Constant {
            declaration: *induction,
            levels: vec![proof_admission::Level::Constant(0)],
        });
        let mut recursor = arena.insert(Term::Apply {
            function: recursor,
            argument: cases.motive,
        });
        for &branch in &cases.branches {
            recursor = arena.insert(Term::Apply {
                function: recursor,
                argument: branch,
            });
        }
        operands.remove(subject);
        return step_plain_induction(
            arena,
            context,
            definitions,
            &shape,
            recursor,
            cases.branches[case],
            case,
            &fields,
            &operands,
            conversion,
        );
    }
    if !arguments.is_empty() {
        let function = match arena.get(function) {
            Term::Constant { .. } | Term::Variable(_) => function,
            Term::Dummy
            | Term::Sort(_)
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Apply { .. }
            | Term::Sigma { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::CaseTwo { .. }
            | Term::Id { .. }
            | Term::Refl { .. }
            | Term::IdEliminate { .. }
            | Term::Empty
            | Term::EmptyEliminate { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashEliminate { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxEliminate { .. } => {
                normal_children(arena, context, definitions, function, conversion)?
            }
        };
        let mut operands = Vec::with_capacity(arguments.len());
        for &argument in &arguments {
            operands.push(normal(arena, context, definitions, argument, conversion)?);
        }
        return Ok(arena.apply_arguments(function, &operands));
    }
    normal_children(arena, context, definitions, function, conversion)
}

pub(super) fn normal_children(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    term: TermHandle,
    conversion: &mut Budget,
) -> Result<TermHandle, SearchError> {
    let node = arena.get(term);
    let mut children = Vec::with_capacity(4);
    let mut changed = false;
    for child in node.children() {
        let normal = normal(arena, context, definitions, child, conversion)?;
        changed |= normal != child;
        children.push(normal);
    }
    // A projection of a pair is that component. The pair is often what a
    // definition with a record result computes to once its subject is a
    // case, such as `divide_step(Zero, k, q, c).quotient`, and the head was
    // normalized before its child unfolded.
    match (&node, children.as_slice()) {
        (Term::Fst { .. }, [pair]) => {
            if let Term::Pair { first, .. } = arena.get(*pair) {
                return Ok(first);
            }
        }
        (Term::Snd { .. }, [pair]) => {
            if let Term::Pair { second, .. } = arena.get(*pair) {
                return Ok(second);
            }
        }
        (
            Term::Dummy
            | Term::Variable(..)
            | Term::Sort(..)
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Apply { .. }
            | Term::Sigma { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::CaseTwo { .. }
            | Term::Id { .. }
            | Term::Refl { .. }
            | Term::IdEliminate { .. }
            | Term::Empty
            | Term::EmptyEliminate { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashEliminate { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxEliminate { .. }
            | Term::Constant { .. },
            _,
        ) => {}
    }
    // A pair of both projections of one value is that value: the kernel
    // converts the two, and the search compares terms by their spelling.
    if let (Term::Pair { .. }, [first, second]) = (&node, children.as_slice())
        && let (Term::Fst { pair: left }, Term::Snd { pair: right }) =
            (arena.get(*first), arena.get(*second))
        && arena.structurally_equal(left, right)
    {
        return Ok(left);
    }
    Ok(if changed {
        arena.insert(node.rebuilt(&children))
    } else {
        term
    })
}
