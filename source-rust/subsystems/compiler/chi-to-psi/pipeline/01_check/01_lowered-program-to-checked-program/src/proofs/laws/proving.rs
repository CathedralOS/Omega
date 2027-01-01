// Proof-term construction for law scripts: case splits, structural/fuel/mutual induction, and quotient/set rules.

use super::*;

/// Where one step of a law's proof stands: the variables it is under and what
/// it has to work with. Every term here is stated under `telescope`.
pub(super) struct Frame {
    /// The type of each variable, outermost first, each stated under the
    /// ones before it: the law's formals and a proof of each premise, and
    /// inside a case that case's fields and hypotheses before them.
    pub(super) telescope: Vec<TermHandle>,
    pub(super) goal: TermHandle,
    /// What each formal of the law stands for, then each field of the
    /// enclosing cases.
    pub(super) names: Vec<TermHandle>,
    /// The proofs in hand: the premises and what enclosing cases cited.
    pub(super) evidence: Vec<TermHandle>,
    /// The law at each field of the induction's case that holds the data
    /// itself, by field; `None` at a payload field and empty outside one.
    pub(super) hypotheses: Vec<Option<TermHandle>>,
    /// In a mutual block's induction, the machine whose law each field's
    /// hypothesis is: the law of the member the field holds. Empty when
    /// every hypothesis is the law's own.
    pub(super) companions: Vec<Option<symbols::SymbolHandle>>,
}

/// What a split is for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Split {
    /// A case analysis inside a case.
    Cases,
    /// The law's induction on one of its formals.
    Induction,
    /// The induction on fuel of a law about a machine defined on fuel. Its
    /// cases bind units of fuel, which the body's script never names. A
    /// unit of fuel is guarded by `ranked ∸ rest`, the truncated
    /// subtraction at entry `order`, so its case splits on that first.
    Fuel { order: u32, ranked: u32 },
    /// The split on a unit of fuel's guard: a case analysis whose field
    /// the body's script never names either.
    Guard,
}

pub(super) struct Proving<'p> {
    pub(super) arena: &'p mut TermArena,
    pub(super) closed: &'p Context, // Empty local context pinned to the declaration prefix before `law.statement`.
    pub(super) definitions: &'p Definitions,
    pub(super) licenses: Licenses<'p>,
    pub(super) entries: &'p [SignatureEntry],
    pub(super) laws: &'p [Law],
    pub(super) quotients: Option<proof_admission::QuotientScheme>,
    pub(super) law: &'p Law, // The law currently being proved (replaced per member during mutual induction).
}

impl Proving<'_> {
    pub(super) fn held(&mut self, frame: &Frame) -> Vec<TermHandle> {
        // Only the checked second projection of a record supplies its
        // stored conditions. Each component still has its exact subject.
        let mut held = frame.evidence.clone();
        for (at, &ty) in frame.telescope.iter().enumerate() {
            let Term::Constant { declaration, .. } = self.arena.get(ty) else {
                continue;
            };
            if let Some(SignatureEntryKind::Record {
                strict_conditions, ..
            }) = self
                .entries
                .get(declaration as usize)
                .map(|entry| &entry.kind)
                && *strict_conditions > 0
            {
                let record = variable(self.arena, frame.telescope.len() - 1 - at);
                let proofs = self.arena.insert(Term::Snd { pair: record });
                held.extend((0..*strict_conditions).map(|index| {
                    self.arena
                        .tuple_component(proofs, index, *strict_conditions)
                }));
            }
        }
        held
    }

    /// The proof of the frame's goal by one script: its citations, then
    /// either a search with them or the script's own cases. `reported` is
    /// the case of the law's first split a failure is reported under.
    pub(super) fn case(
        &mut self,
        frame: Frame,
        script: &LawCase,
        reported: Option<usize>,
    ) -> Result<TermHandle, Failure> {
        let mut context = self.closed.clone();
        for &ty in &frame.telescope {
            context = context.extend(ty);
        }
        let held = self.held(&frame);
        // A stored squash can supply a premise only inside strict elimination.
        // When the whole proof is one pointwise theorem, check its statement
        // at every fresh index there. All its premises are still required.
        // A script with other calls or recursion must check those as written.
        if script.split.is_none()
            && let [citation] = script.citations.as_slice()
            && citation.descent.is_none()
            && matches!(citation.evidence, Evidence::Statement(_))
            && {
                let mut whnf_budget = Budget::new(SEARCH_COMPUTING);
                let whnf_goal = proof_admission::weak_head_normalize(
                    self.arena,
                    context.signature(),
                    frame.goal,
                    &mut whnf_budget,
                )
                .unwrap_or(frame.goal);
                matches!(
                    self.arena.get(whnf_goal),
                    Term::Squash { .. } | Term::Box { .. }
                )
            }
            && let Some(proof) = self.cited_arrow(&context, &frame, &held, &script.citations)
        {
            return Ok(proof);
        }
        let hypotheses = &frame.hypotheses;
        let evidence = Cited {
            arena: self.arena,
            context: &context,
            definitions: self.definitions,
            licenses: self.licenses,
            laws: self.laws,
            law: self.law,
            names: &frame.names,
            held,
            hypothesis: &|field| hypotheses.get(field as usize).copied().flatten(),
            companions: &frame.companions,
        }
        .evidence(&script.citations)
        .map_err(|error| error.failure(reported))?;
        let mut evidence = evidence;
        if script.split.is_none() {
            evidence.extend(self.lift_points(&context, frame.goal));
        }
        match &script.split {
            None => {
                if let Some(proof) =
                    self.cited_arrow(&context, &frame, &evidence, &script.citations)
                {
                    return Ok(proof);
                }
                let proved = {
                    let mut budget = Budget::new(SEARCH_COMPUTING);
                    let mut env = crate::equality::EqualitySearchEnv {
                        arena: self.arena,
                        context: &context,
                        definitions: self.definitions,
                        conversion: &mut budget,
                    };
                    prove_licensed(&mut env, frame.goal, &evidence, self.licenses, SEARCH_STEPS)
                };
                match proved {
                    // Plain data is a set (Hedberg's theorem, no UIP), two classes
                    // of a quotient are equal when their representatives are
                    // related (soundness), and equal classes imply related
                    // representatives (effectivity, using the selected
                    // `MereEquivalence` laws).
                    // A search that spent its budget still leaves these rules
                    // to try: each is one step, whatever the search explored.
                    Err(searched @ (SearchError::NoProof | SearchError::Budget(_))) => self
                        .is_mere(&context, frame.goal)
                        .and_then(|proof| match proof {
                            Some(proof) => Ok(Some(proof)),
                            None => self.sound(&context, frame.goal, &evidence),
                        })
                        .and_then(|proof| match proof {
                            Some(proof) => Ok(Some(proof)),
                            None => self.effective(&context, frame.goal, &evidence),
                        })
                        .and_then(|proof| proof.ok_or(searched))
                        .map_err(|error| failure(reported, error)),
                    proved => proved.map_err(|error| failure(reported, error)),
                }
            }
            Some(split) => {
                let frame = Frame { evidence, ..frame };
                match split.subject {
                    // A value an enclosing case already took apart is no
                    // longer a variable and has no cases left.
                    SplitSubject::Name(name) => {
                        let count = frame.telescope.len();
                        let place = match frame
                            .names
                            .get(name as usize)
                            .map(|&name| self.arena.get(name))
                        {
                            Some(Term::Variable(index)) => count.checked_sub(index as usize + 1),
                            _ => None,
                        }
                        .ok_or_else(|| failure(reported, SearchError::NoProof))?;
                        self.split(
                            frame,
                            place,
                            split.data,
                            &split.cases,
                            Split::Cases,
                            reported,
                        )
                    }
                    SplitSubject::Value(value) => {
                        let value = instantiate(self.arena, value, &frame.names);
                        self.split_value(
                            frame,
                            &context,
                            value,
                            split.data,
                            &split.cases,
                            Split::Cases,
                            reported,
                        )
                    }
                }
            }
        }
    }

    /// The point computation of each operation lifted to a quotient that
    /// the goal applies to a class: `lift(.., f, ..)` at the class of `a`
    /// is `f a` (`QUOTIENT_LIFT_BETA`). A lifted operation is defined by
    /// the kernel's `lift`, which does not compute, so these are the only
    /// equations a proof can rewrite it with. Only applications outside any
    /// binder of the goal are collected: each proof is stated in the case's
    /// context. What a point computes to is searched as well, so an
    /// operation on two classes gives both of its points. A signature with
    /// no quotient has none, and a goal the search cannot compute gives
    /// none: the search then fails on it as before.
    pub(super) fn lift_points(&mut self, context: &Context, goal: TermHandle) -> Vec<TermHandle> {
        let mut points = Vec::new();
        let Some(scheme) = self.quotients else {
            return points;
        };
        if !self
            .entries
            .iter()
            .any(|entry| matches!(entry.kind, SignatureEntryKind::Quotient { .. }))
        {
            return points;
        }
        let _ = self.collect_lift_points(context, scheme, goal, &mut points, 0);
        points
    }

    fn collect_lift_points(
        &mut self,
        context: &Context,
        scheme: proof_admission::QuotientScheme,
        raw_term: TermHandle,
        points: &mut Vec<TermHandle>,
        depth: usize,
    ) -> TermHandle {
        const MAX_LIFT_POINT_DEPTH: usize = 32;
        if depth >= MAX_LIFT_POINT_DEPTH {
            return raw_term;
        }
        let retain = |declaration: u32| self.definitions.retains_in_whnf(declaration);
        let Ok(term) = proof_admission::weak_head_normalize_retaining(
            self.arena,
            context.signature(),
            raw_term,
            &mut Budget::new(SEARCH_COMPUTING),
            &retain,
        ) else {
            return raw_term;
        };
        let (head, arguments) = super::super::equality::spine(self.arena, term);
        if let Term::Constant {
            declaration,
            levels,
        } = self.arena.get(head)
            && declaration == scheme.lift
            && arguments.len() >= 7
        {
            let [carrier, relation, result, sets, operation, respect, class] = [
                arguments[0],
                arguments[1],
                arguments[2],
                arguments[3],
                arguments[4],
                arguments[5],
                arguments[6],
            ];
            let extra = &arguments[7..];
            // Reduce the quotient-class argument bottom-up first so nested
            // lifted operations like `neg(neg(x))` or `add(add(x, y), z)`
            // expose their inner `scheme.project` representative to the
            // enclosing `scheme.lift`.
            let class_reduced = self.collect_lift_points(context, scheme, class, points, depth + 1);
            for &arg in extra {
                let _ = self.collect_lift_points(context, scheme, arg, points, depth + 1);
            }
            let class_whnf = proof_admission::weak_head_normalize_retaining(
                self.arena,
                context.signature(),
                class_reduced,
                &mut Budget::new(SEARCH_COMPUTING),
                &retain,
            )
            .unwrap_or(class_reduced);
            let (projected, projection) = super::super::equality::spine(self.arena, class_whnf);
            if let (
                Term::Constant {
                    declaration: proj_decl,
                    ..
                },
                [over, by, representative],
            ) = (self.arena.get(projected), projection.as_slice())
                && proj_decl == scheme.project
                && self.arena.structurally_equal(*over, carrier)
                && self.arena.structurally_equal(*by, relation)
            {
                let point = self.arena.insert(Term::Constant {
                    declaration: scheme.lift_beta,
                    levels,
                });
                let beta = self.arena.apply_arguments(
                    point,
                    &[
                        carrier,
                        relation,
                        result,
                        sets,
                        operation,
                        respect,
                        *representative,
                    ],
                );
                if !points
                    .iter()
                    .any(|&existing| self.arena.structurally_equal(existing, beta))
                {
                    points.push(beta);
                }
                // What the point computes to may apply a lifted operation
                // again: an operation on k classes is a chain of hoisted
                // `lift` levels, and its reduced form may itself be a
                // `scheme.project` consumed by an outer `scheme.lift`.
                let mut computed = self.arena.apply_arguments(operation, &[*representative]);
                if !extra.is_empty() {
                    computed = self.arena.apply_arguments(computed, extra);
                }
                return self.collect_lift_points(context, scheme, computed, points, depth + 1);
            }
            return term;
        }
        let children: Vec<TermHandle> = self
            .arena
            .get(term)
            .bound_children()
            .filter(|&(_, bound)| bound == 0)
            .map(|(child, _)| child)
            .collect();
        for child in children {
            let _ = self.collect_lift_points(context, scheme, child, points, depth + 1);
        }
        term
    }

    /// A proof that two classes of a quotient are equal, by the quotient's
    /// soundness law: `goal` equates the projections of two representatives,
    /// and the evidence proves that the relation holds between them. `None`
    /// when the goal is not of that form.
    pub(super) fn sound(
        &mut self,
        context: &Context,
        goal: TermHandle,
        evidence: &[TermHandle],
    ) -> Result<Option<TermHandle>, SearchError> {
        let Term::Id { ty, left, right } = self.arena.get(goal) else {
            return Ok(None);
        };
        let Term::Constant { declaration, .. } = self.arena.get(ty) else {
            return Ok(None);
        };
        if !matches!(
            self.entries
                .get(declaration as usize)
                .map(|entry| &entry.kind),
            Some(SignatureEntryKind::Quotient { .. })
        ) {
            return Ok(None);
        }
        let Some(scheme) = self.quotients else {
            return Ok(None);
        };
        let Some(family) = quotient_family(self.arena, context.signature(), scheme, ty) else {
            return Ok(None);
        };
        let mut sort_budget = Budget::new(SEARCH_COMPUTING);
        let Ok(ty_sort_val) =
            proof_admission::infer_sort(self.arena, context, ty, &mut sort_budget)
        else {
            return Ok(None);
        };
        let proof_admission::Sort::Type(ty_level) = ty_sort_val.clone() else {
            return Ok(None);
        };
        let ty_sort = self.arena.insert(Term::Sort(ty_sort_val));
        let orig_left = left;
        let orig_right = right;
        let reduce_to_projected = |arena: &mut TermArena,
                                   orig_side: TermHandle|
         -> Option<(TermHandle, Option<TermHandle>)> {
            let mut current = orig_side;
            let mut chain: Option<TermHandle> = None;
            let mut used = vec![false; evidence.len()];
            for _ in 0..=evidence.len() {
                if let Some(rep) =
                    projected_representative(arena, context.signature(), &family, current)
                {
                    return Some((rep, chain));
                }
                let mut advanced = None;
                for (idx, &step) in evidence.iter().enumerate() {
                    if used[idx] {
                        continue;
                    }
                    let mut step_budget = Budget::new(SEARCH_COMPUTING);
                    let Ok(step_ty) =
                        proof_admission::infer_type(arena, context, step, &mut step_budget)
                    else {
                        continue;
                    };
                    let Ok(step_ty) = proof_admission::weak_head_normalize(
                        arena,
                        context.signature(),
                        step_ty,
                        &mut step_budget,
                    ) else {
                        continue;
                    };
                    let Term::Id {
                        ty: eq_ty,
                        left: eq_left,
                        right: eq_right,
                    } = arena.get(step_ty)
                    else {
                        continue;
                    };
                    if arena.structurally_equal(eq_left, eq_right) {
                        continue;
                    }
                    let eq_ty_ok = arena.structurally_equal(eq_ty, ty)
                        || proof_admission::convertible(
                            arena,
                            context,
                            eq_ty,
                            ty,
                            ty_sort,
                            &mut step_budget,
                        )
                        .unwrap_or(false);
                    if !eq_ty_ok {
                        continue;
                    }
                    if proof_admission::convertible(
                        arena,
                        context,
                        current,
                        eq_left,
                        ty,
                        &mut step_budget,
                    )
                    .unwrap_or(false)
                    {
                        used[idx] = true;
                        advanced = Some((eq_right, step));
                        break;
                    }
                }
                let (next, step) = advanced?;
                chain = Some(match chain {
                    None => step,
                    Some(prev) => family.identity_law(
                        arena,
                        scheme.id_trans,
                        ty_level.clone(),
                        &[ty, orig_side, current, next, prev, step],
                    ),
                });
                current = next;
            }
            None
        };
        let Some((left, left_proof)) = reduce_to_projected(self.arena, orig_left) else {
            return Ok(None);
        };
        let Some((right, right_proof)) = reduce_to_projected(self.arena, orig_right) else {
            return Ok(None);
        };
        let related = self.arena.apply_arguments(family.relation, &[left, right]);
        let finish = |arena: &mut TermArena, held: TermHandle| {
            let mid = family.sound(arena, left, right, held);
            let proj_left = family.project(arena, left);
            let proj_right = family.project(arena, right);
            let mut proof = match left_proof {
                None => mid,
                Some(lp) => family.identity_law(
                    arena,
                    scheme.id_trans,
                    ty_level.clone(),
                    &[ty, orig_left, proj_left, proj_right, lp, mid],
                ),
            };
            if let Some(rp) = right_proof {
                let sym_rp = family.identity_law(
                    arena,
                    scheme.id_sym,
                    ty_level.clone(),
                    &[ty, orig_right, proj_right, rp],
                );
                proof = family.identity_law(
                    arena,
                    scheme.id_trans,
                    ty_level.clone(),
                    &[ty, orig_left, proj_right, orig_right, proof, sym_rp],
                );
            }
            proof
        };
        // Convergence may already be supplied for these representatives.
        // Check the exact relation before searching inside its definition.
        let mut budget = Budget::new(SEARCH_COMPUTING);
        for &candidate in evidence {
            match proof_admission::check_type(self.arena, context, candidate, related, &mut budget)
            {
                Ok(()) => return Ok(Some(finish(self.arena, candidate))),
                Err(CoreError::StepCeiling) => return Err(CoreError::StepCeiling.into()),
                Err(_) => {}
            }
        }
        let related = normal(
            self.arena,
            context,
            self.definitions,
            related,
            &mut Budget::new(SEARCH_COMPUTING),
        )?;
        let mut budget = Budget::new(SEARCH_COMPUTING);
        let mut env = crate::equality::EqualitySearchEnv {
            arena: self.arena,
            context,
            definitions: self.definitions,
            conversion: &mut budget,
        };
        let held = prove_licensed(&mut env, related, evidence, self.licenses, SEARCH_STEPS)?;
        Ok(Some(finish(self.arena, held)))
    }

    /// A derived proof of `IsMere(Id D x y)` (`Π (p q: Id D x y). Id (Id D x y) p q`)
    /// when `D` is plain inductive data, using `PlainData::is_set` (Hedberg's
    /// theorem, zero assumptions, no UIP).
    pub(super) fn is_mere(
        &mut self,
        context: &Context,
        goal: TermHandle,
    ) -> Result<Option<TermHandle>, SearchError> {
        let Term::Pi {
            domain: prop,
            codomain: inner,
        } = self.arena.get(goal)
        else {
            return Ok(None);
        };
        let Term::Pi {
            domain: prop_1,
            codomain: eq,
        } = self.arena.get(inner)
        else {
            return Ok(None);
        };
        let Term::Id {
            ty: prop_2,
            left: left_var,
            right: right_var,
        } = self.arena.get(eq)
        else {
            return Ok(None);
        };
        if !matches!(self.arena.get(left_var), Term::Variable(1))
            || !matches!(self.arena.get(right_var), Term::Variable(0))
        {
            return Ok(None);
        }
        let expected_under_one_binder = proof_admission::shift(self.arena, prop, 0, 1);
        let expected_under_two_binders = proof_admission::shift(self.arena, prop, 0, 2);
        if !self
            .arena
            .structurally_equal(prop_1, expected_under_one_binder)
            || !self
                .arena
                .structurally_equal(prop_2, expected_under_two_binders)
        {
            return Ok(None);
        }
        self.mere_proof(context, prop, &[])
    }

    /// Reads the checked `QuotientFamily` (`scheme`, `levels`, `carrier`,
    /// `relation`) of a `SignatureEntryKind::Quotient` declaration.
    pub(super) fn quotient_family(
        &mut self,
        signature: &Signature,
        quotient_entry: u32,
    ) -> Option<proof_admission::QuotientFamily> {
        let scheme = self.quotients?;
        if !matches!(
            self.entries
                .get(quotient_entry as usize)
                .map(|entry| &entry.kind),
            Some(SignatureEntryKind::Quotient { .. })
        ) {
            return None;
        }
        let definition = signature.get(quotient_entry)?;
        let body = definition.body?;
        let (head, arguments) = super::super::equality::spine(self.arena, body);
        let Term::Constant {
            declaration,
            levels,
        } = self.arena.get(head)
        else {
            return None;
        };
        if declaration != scheme.quotient {
            return None;
        }
        let [carrier, relation] = arguments.as_slice() else {
            return None;
        };
        Some(proof_admission::QuotientFamily {
            scheme,
            levels: levels.try_into().ok()?,
            carrier: *carrier,
            relation: *relation,
        })
    }

    /// Constructs a checked kernel proof of `IsMere(prop)`
    /// (`(p q : prop) -> Id prop p q`) without UIP or function extensionality:
    /// - `Box<S>` via `scheme.box_prop`
    /// - `Id Q x y` via `scheme.set`
    /// - `Id D x y` via `PlainData::is_set` (Hedberg) or `SourceIntegerTheory::set_proof`
    /// - or an explicit `IsMere(prop)` witness already in `evidence`.
    ///
    /// Returns `Ok(None)` (fails closed) on any unproved target type.
    pub(super) fn mere_proof(
        &mut self,
        context: &Context,
        prop: TermHandle,
        evidence: &[TermHandle],
    ) -> Result<Option<TermHandle>, SearchError> {
        let retain = |declaration: u32| self.definitions.retains_in_whnf(declaration);
        let prop_normal = proof_admission::weak_head_normalize_retaining(
            self.arena,
            context.signature(),
            prop,
            &mut Budget::new(SEARCH_COMPUTING),
            &retain,
        )?;
        // Any two boxes of one strict type are equal (`scheme.box_prop`,
        // from the quotient scheme, which every signature with a quotient
        // carries), so a boxed squash relation is a mere proposition.
        if let Term::Box { ty: strict } = self.arena.get(prop_normal) {
            let Some(scheme) = self.quotients else {
                return Ok(None);
            };
            if !self
                .entries
                .iter()
                .any(|entry| matches!(entry.kind, SignatureEntryKind::Quotient { .. }))
            {
                return Ok(None);
            }
            let sort = proof_admission::infer_type(
                self.arena,
                context,
                strict,
                &mut Budget::new(SEARCH_COMPUTING),
            )?;
            let Term::Sort(Sort::Strict(level)) = self.arena.get(sort) else {
                return Ok(None);
            };
            let mere = self.arena.insert(Term::Constant {
                declaration: scheme.box_prop,
                levels: vec![level],
            });
            return Ok(Some(self.arena.apply_arguments(mere, &[strict])));
        }
        if let Term::Id { ty, left, right } = self.arena.get(prop_normal) {
            let mut set_proof = None;
            if let Term::Constant { declaration, .. } = self.arena.get(ty) {
                match self
                    .entries
                    .get(declaration as usize)
                    .map(|entry| &entry.kind)
                {
                    Some(SignatureEntryKind::Quotient { .. }) => {
                        set_proof =
                            self.quotient_family(context.signature(), declaration)
                                .map(|family| {
                                    family.law(self.arena, family.scheme.set, Vec::new(), &[])
                                });
                    }
                    Some(SignatureEntryKind::Data { shape, .. }) => {
                        set_proof = shape.is_set(self.arena, declaration);
                    }
                    Some(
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
                        | SignatureEntryKind::Scheme,
                    )
                    | None => {}
                }
            }
            if set_proof.is_none() {
                let carrier = proof_admission::weak_head_normalize(
                    self.arena,
                    context.signature(),
                    ty,
                    &mut Budget::new(SEARCH_COMPUTING),
                )?;
                let (head, arguments) = super::super::equality::spine(self.arena, carrier);
                if let (
                    Some(scheme),
                    Term::Constant {
                        declaration,
                        levels,
                    },
                    [carrier_arg, relation_arg],
                ) = (self.quotients, self.arena.get(head), arguments.as_slice())
                    && declaration == scheme.quotient
                {
                    if let Ok(levels) = levels.try_into() {
                        let family = proof_admission::QuotientFamily {
                            scheme,
                            levels,
                            carrier: *carrier_arg,
                            relation: *relation_arg,
                        };
                        set_proof = Some(family.law(self.arena, scheme.set, Vec::new(), &[]));
                    }
                } else if let (Term::Constant { declaration, .. }, []) =
                    (self.arena.get(head), arguments.as_slice())
                {
                    set_proof = proof_admission::SourceIntegerTheory::set_proof(
                        self.arena,
                        context.signature().declarations(),
                        declaration,
                    );
                }
            }
            if let Some(set_proof) = set_proof {
                return Ok(Some(self.arena.apply_arguments(set_proof, &[left, right])));
            }
        }
        // Check whether an explicit `IsMere(prop)` witness is already in `evidence`.
        if !evidence.is_empty() {
            let prop_1 = shift(self.arena, prop, 0, 1);
            let prop_2 = shift(self.arena, prop, 0, 2);
            let left_var = variable(self.arena, 1);
            let right_var = variable(self.arena, 0);
            let eq = self.arena.insert(Term::Id {
                ty: prop_2,
                left: left_var,
                right: right_var,
            });
            let inner = self.arena.insert(Term::Pi {
                domain: prop_1,
                codomain: eq,
            });
            let expected_mere = self.arena.insert(Term::Pi {
                domain: prop,
                codomain: inner,
            });
            let mut budget = Budget::new(SEARCH_COMPUTING);
            if let Ok(mere_sort) =
                proof_admission::infer_type(self.arena, context, expected_mere, &mut budget)
            {
                for &candidate in evidence {
                    if let Ok(found) =
                        proof_admission::infer_type(self.arena, context, candidate, &mut budget)
                        && convertible(
                            self.arena,
                            context,
                            found,
                            expected_mere,
                            mere_sort,
                            &mut budget,
                        )
                        .unwrap_or(false)
                    {
                        return Ok(Some(candidate));
                    }
                }
            }
        }
        Ok(None)
    }

    /// A proof of `R(a, b)` from evidence of `Id Q (project a) (project b)`,
    /// using the quotient's effectivity assumption and its four selected
    /// `MereEquivalence` laws (`[propositional, reflexive, symmetric, transitive]`).
    pub(super) fn effective(
        &mut self,
        context: &Context,
        goal: TermHandle,
        evidence: &[TermHandle],
    ) -> Result<Option<TermHandle>, SearchError> {
        let Some(scheme) = self.quotients else {
            return Ok(None);
        };
        let mut budget = Budget::new(SEARCH_COMPUTING);
        let goal_normal = normal(self.arena, context, self.definitions, goal, &mut budget)?;
        for &item in evidence {
            let Ok(item_ty) = proof_admission::infer_type(self.arena, context, item, &mut budget)
            else {
                continue;
            };
            let Term::Id { ty, left, right } = self.arena.get(item_ty) else {
                continue;
            };
            let Term::Constant { declaration, .. } = self.arena.get(ty) else {
                continue;
            };
            let Some(&SignatureEntryKind::Quotient {
                laws: [propositional, reflexive, symmetric, transitive],
                ..
            }) = self
                .entries
                .get(declaration as usize)
                .map(|entry| &entry.kind)
            else {
                continue;
            };
            let Some((family, [left_rep, right_rep])) =
                projected_representatives(self.arena, context.signature(), scheme, ty, left, right)
            else {
                continue;
            };
            let related = self
                .arena
                .apply_arguments(family.relation, &[left_rep, right_rep]);
            let related_normal =
                normal(self.arena, context, self.definitions, related, &mut budget)?;
            if self.arena.structurally_equal(related_normal, goal_normal) {
                let relation_laws = proof_admission::EquivalenceProofs {
                    propositional: constant(self.arena, propositional),
                    reflexive: constant(self.arena, reflexive),
                    symmetric: constant(self.arena, symmetric),
                    transitive: constant(self.arena, transitive),
                };
                return Ok(Some(family.effective(
                    self.arena,
                    &relation_laws,
                    left_rep,
                    right_rep,
                    item,
                )));
            }
        }
        Ok(None)
    }

    /// The proof of the frame's goal by the cases of a computed value.
    ///
    /// The goal is first stated for any value `s` in the computed one's
    /// place, together with a proof that the computed value equals `s`.
    /// Splitting on `s` then puts each case where the computed value stood
    /// in the goal, so a definition that chooses by that value computes,
    /// and gives the case the equality as evidence for whatever else names
    /// the computed value. The whole is applied to the computed value and
    /// the proof that it equals itself. `value` is stated under the
    /// frame's telescope, and `how` is `Split::Cases` or `Split::Guard`.
    pub(super) fn split_value(
        &mut self,
        frame: Frame,
        context: &Context,
        value: TermHandle,
        data: u32,
        cases: &[LawCase],
        how: Split,
        reported: Option<usize>,
    ) -> Result<TermHandle, Failure> {
        let unproved = |error| failure(reported, error);
        let mut computing = Budget::new(SEARCH_COMPUTING);
        let value = normal(self.arena, context, self.definitions, value, &mut computing)
            .map_err(unproved)?;
        let Term::Id { ty, left, right } = self.arena.get(frame.goal) else {
            return Err(unproved(SearchError::NoProof));
        };
        let left = normal(self.arena, context, self.definitions, left, &mut computing)
            .map_err(unproved)?;
        let right = normal(self.arena, context, self.definitions, right, &mut computing)
            .map_err(unproved)?;
        let goal = self.arena.insert(Term::Id { ty, left, right });
        let subject = constant(self.arena, data);
        // Under `s`: the goal with `s` for the value, and `value = s`.
        let stated = abstracted(self.arena, goal, value);
        let lifted = shift(self.arena, value, 0, 1);
        let fresh_subject = variable(self.arena, 0);
        let equation = self.arena.insert(Term::Id {
            ty: subject,
            left: lifted,
            right: fresh_subject,
        });
        let count = frame.telescope.len();
        let mut telescope = frame.telescope;
        telescope.extend([subject, equation]);
        let under = |arena: &mut TermArena, terms: &[TermHandle]| -> Vec<TermHandle> {
            terms.iter().map(|&term| shift(arena, term, 0, 2)).collect()
        };
        let mut evidence = under(self.arena, &frame.evidence);
        evidence.push(variable(self.arena, 0));
        let inner = Frame {
            goal: shift(self.arena, stated, 0, 1),
            names: under(self.arena, &frame.names),
            evidence,
            hypotheses: frame
                .hypotheses
                .iter()
                .map(|held| held.map(|held| shift(self.arena, held, 0, 2)))
                .collect(),
            companions: frame.companions,
            telescope,
        };
        let mut proof = self.split(inner, count, data, cases, how, reported)?;
        proof = self.arena.insert(Term::Lambda {
            domain: equation,
            body: proof,
        });
        proof = self.arena.insert(Term::Lambda {
            domain: subject,
            body: proof,
        });
        let reflexivity = self.arena.insert(Term::Refl { ty: subject, value });
        Ok(self.arena.apply_arguments(proof, &[value, reflexivity]))
    }

    /// The proof of the frame's goal in a case of fuel with a unit `rest`
    /// left, by the cases of its guard `ranked ∸ rest`: at zero the unit is
    /// spent doing nothing, so the law at the rest of the fuel and the same
    /// arguments is the goal; otherwise the definition runs its body, which
    /// `script` argues.
    pub(super) fn guard(
        &mut self,
        frame: Frame,
        order: u32,
        ranked: u32,
        rest: TermHandle,
        data: u32,
        script: &LawCase,
        reported: Option<usize>,
    ) -> Result<TermHandle, Failure> {
        let Some(SignatureEntryKind::Data { shape, .. }) =
            self.entries.get(data as usize).map(|entry| &entry.kind)
        else {
            return Err(failure(reported, SearchError::NoProof));
        };
        let Some(&formal) = frame.names.get(ranked as usize) else {
            return Err(failure(reported, SearchError::NoProof));
        };
        let count = self.law.formals.len();
        let same = LawCase {
            citations: vec![Citation {
                evidence: Evidence::Fuel,
                arguments: (0..count)
                    .map(|formal| variable(self.arena, frame.names.len() - 1 - formal))
                    .collect(),
                descent: None,
            }],
            ..LawCase::default()
        };
        let cases: Vec<LawCase> = (0..shape.cases())
            .map(|case| {
                if shape.arity(case) == 0 {
                    same.clone()
                } else {
                    script.clone()
                }
            })
            .collect();
        let monus = constant(self.arena, order);
        let value = self.arena.apply_arguments(monus, &[formal, rest]);
        let mut context = self.closed.clone();
        for &ty in &frame.telescope {
            context = context.extend(ty);
        }
        self.split_value(frame, &context, value, data, &cases, Split::Guard, reported)
    }

    /// The proof of the frame's goal by the cases of the variable at `place`
    /// in its telescope.
    ///
    /// What the variable must satisfy
    /// is the goal for the variables bound after it, whose types may name
    /// it, so the motive binds those again after it, in their order. Each
    /// case is then proved for arbitrary fields with those variables bound
    /// anew at the case's value, and the whole is applied to the frame's own
    /// variables.
    ///
    /// An induction (`Split::Induction`, `Split::Fuel`) gives the law at each
    /// field of the case, which is what a self-citation names. Its motive
    /// binds the variables before the subject again too, so the hypothesis
    /// holds for every value of the other formals. A split inside a case
    /// leaves them bound where they are, which keeps the enclosing case's
    /// hypotheses out of its motive.
    pub(super) fn split(
        &mut self,
        frame: Frame,
        place: usize,
        data: u32,
        cases: &[LawCase],
        how: Split,
        reported: Option<usize>,
    ) -> Result<TermHandle, Failure> {
        let induction = matches!(how, Split::Induction | Split::Fuel { .. });
        let unproved = || failure(reported, SearchError::NoProof);
        let Some(SignatureEntryKind::Data { shape, .. }) =
            self.entries.get(data as usize).map(|entry| &entry.kind)
        else {
            return Err(unproved());
        };
        // A law's induction over a member of a mutual block takes every
        // member's law; a case analysis is the block's recursor with motives
        // into `Two` at the other members (`PlainData::analysis_motives`).
        if shape.is_mutual() && how == Split::Induction {
            return self.mutual_induction(frame, place, data, shape, cases, reported);
        }
        if shape.is_mutual() && matches!(how, Split::Fuel { .. }) {
            return Err(unproved());
        }
        let count = frame.telescope.len();
        let Some(index) = count.checked_sub(place + 1) else {
            return Err(unproved());
        };
        if cases.len() != shape.cases() {
            return Err(unproved());
        }
        let kept = if induction { 0 } else { place };
        let others: Vec<usize> = (kept..count).filter(|&entry| entry != place).collect();
        let bound = |arena: &mut TermArena, inner: u32| variable(arena, inner as usize);
        let actuals = rename(self.arena, &others, count, place, count, 1, &bound);
        let mut landing = instantiate(self.arena, frame.goal, &actuals);
        for &other in others.iter().rev() {
            let actuals = rename(self.arena, &others, count, place, other, 1, &bound);
            let domain = instantiate(self.arena, frame.telescope[other], &actuals);
            landing = self.arena.insert(Term::Pi {
                domain,
                codomain: landing,
            });
        }
        // The subject is a formal or a field: its type is a declared
        // constant, stated under nothing.
        let motive = self.arena.insert(Term::Lambda {
            domain: frame.telescope[place],
            body: landing,
        });
        let rest = others.len() as u32;
        let mut branches = Vec::with_capacity(cases.len());
        for (case, script) in cases.iter().enumerate() {
            let value =
                |arena: &mut TermArena, inner: u32| shape.case_value(arena, data, case, inner);
            // An induction's branch stands alone; a case split's keeps the
            // frame it is in.
            let binders = shape.case_binders(self.arena, data, motive, case);
            let between = binders.len();
            let mut telescope = if induction {
                Vec::new()
            } else {
                frame.telescope.clone()
            };
            telescope.extend(binders);
            let fields = telescope.len();
            for &other in &others {
                let actuals = rename(self.arena, &others, count, place, other, between, &value);
                telescope.push(instantiate(self.arena, frame.telescope[other], &actuals));
            }
            let actuals = rename(self.arena, &others, count, place, count, between, &value);
            let mut names: Vec<_> = frame
                .names
                .iter()
                .map(|&name| instantiate(self.arena, name, &actuals))
                .collect();
            // A unit of fuel, or what its guard computed, is no name of the
            // script's.
            if how == Split::Cases || how == Split::Induction {
                for field in 0..shape.arity(case) {
                    names.push(shape.field(self.arena, case, field, rest));
                }
            }
            let hypotheses = if induction {
                (0..shape.arity(case))
                    .map(|field| shape.hypothesis(self.arena, case, field, rest))
                    .collect()
            } else {
                frame
                    .hypotheses
                    .iter()
                    .map(|held| held.map(|held| instantiate(self.arena, held, &actuals)))
                    .collect()
            };
            let inner = Frame {
                goal: instantiate(self.arena, frame.goal, &actuals),
                names,
                evidence: frame
                    .evidence
                    .iter()
                    .map(|&held| instantiate(self.arena, held, &actuals))
                    .collect(),
                hypotheses,
                companions: if induction {
                    Vec::new()
                } else {
                    frame.companions.clone()
                },
                telescope,
            };
            let bound_again = inner.telescope[fields..].to_vec();
            let reported = reported.or(Some(case));
            let mut branch = match how {
                Split::Fuel { order, ranked } if shape.arity(case) == 1 => {
                    let rest = shape.field(self.arena, case, 0, rest);
                    self.guard(inner, order, ranked, rest, data, script, reported)?
                }
                Split::Cases | Split::Induction | Split::Fuel { .. } | Split::Guard => {
                    self.case(inner, script, reported)?
                }
            };
            for &domain in bound_again.iter().rev() {
                branch = self.arena.insert(Term::Lambda {
                    domain,
                    body: branch,
                });
            }
            branches.push(shape.branch(self.arena, data, motive, case, branch));
        }
        let tree = variable(self.arena, index);
        let cases = shape.induct(self.arena, data, motive, &branches, tree);
        let arguments: Vec<_> = others
            .iter()
            .map(|&other| variable(self.arena, count - 1 - other))
            .collect();
        Ok(self.arena.apply_arguments(cases, &arguments))
    }

    /// The proof of a law over a member of a mutual block of data by the
    /// block's induction. Its recursor takes a motive per member: the goal
    /// of the law of the group about that member (`LawProof::Cases`'s
    /// `mutual`), or, for a member no law is about, `Two`, whose branches
    /// ignore their fields. As in `split`, a law's motive binds its other
    /// formals and a proof of each premise again, so the hypothesis at a
    /// field holds for every value of them. Every case of every member is a
    /// branch, proved by its law's own script, in which the hypothesis at a
    /// field of a member is that member's law there (`Frame::companions`).
    pub(super) fn mutual_induction(
        &mut self,
        frame: Frame,
        place: usize,
        data: u32,
        shape: &mathematical_kernel::PlainData,
        cases: &[LawCase],
        reported: Option<usize>,
    ) -> Result<TermHandle, Failure> {
        struct Framed {
            frame: Frame,
            place: usize,
            others: Vec<usize>,
        }
        let unproved = || failure(reported, SearchError::NoProof);
        let LawProof::Cases { mutual, .. } = &self.law.proof else {
            return Err(unproved());
        };
        let own = shape.member();
        if mutual.len() != shape.members() as usize
            || mutual[own as usize] != Some(self.law.machine)
        {
            return Err(unproved());
        }
        let laws: Vec<Option<&Law>> = mutual
            .iter()
            .enumerate()
            .map(|(member, machine)| {
                let Some(machine) = machine else {
                    return Ok(None);
                };
                if member as u32 == own {
                    Ok(Some(self.law))
                } else {
                    self.laws
                        .iter()
                        .find(|law| law.machine == *machine)
                        .map(Some)
                        .ok_or_else(unproved)
                }
            })
            .collect::<Result<_, _>>()?;
        // Each law's frame, the formal it dispatches on and its others.
        let mut own_frame = Some((frame, place));
        let mut framed = Vec::with_capacity(laws.len());
        for (member, law) in laws.iter().enumerate() {
            let Some(law) = law else {
                framed.push(None);
                continue;
            };
            let (frame, place) = if member as u32 == own {
                own_frame.take().ok_or_else(unproved)?
            } else {
                let LawProof::Cases { formal, .. } = &law.proof else {
                    return Err(unproved());
                };
                (law_frame(self.arena, law), *formal as usize)
            };
            let count = frame.telescope.len();
            if place >= count {
                return Err(unproved());
            }
            let others = (0..count).filter(|&entry| entry != place).collect();
            framed.push(Some(Framed {
                frame,
                place,
                others,
            }));
        }
        let first = shape.member_entry(data, 0);
        let two = self.arena.insert(Term::Two);
        let bound = |arena: &mut TermArena, inner: u32| variable(arena, inner as usize);
        let mut motives = Vec::with_capacity(framed.len());
        for (member, framed) in framed.iter().enumerate() {
            let Some(Framed {
                frame,
                place,
                others,
            }) = framed
            else {
                let domain = constant(self.arena, first + member as u32);
                motives.push(self.arena.insert(Term::Lambda { domain, body: two }));
                continue;
            };
            let count = frame.telescope.len();
            let actuals = rename(self.arena, others, count, *place, count, 1, &bound);
            let mut landing = instantiate(self.arena, frame.goal, &actuals);
            for &other in others.iter().rev() {
                let actuals = rename(self.arena, others, count, *place, other, 1, &bound);
                let domain = instantiate(self.arena, frame.telescope[other], &actuals);
                landing = self.arena.insert(Term::Pi {
                    domain,
                    codomain: landing,
                });
            }
            motives.push(self.arena.insert(Term::Lambda {
                domain: frame.telescope[*place],
                body: landing,
            }));
        }
        let mut branches = Vec::new();
        for (member, law) in laws.iter().enumerate() {
            let at = shape
                .at_member(member as u32)
                .expect("a member of the block");
            let entry = first + member as u32;
            let (
                Some(law),
                Some(Framed {
                    frame,
                    place,
                    others,
                }),
            ) = (law, &framed[member])
            else {
                for case in 0..at.cases() {
                    let ignored = self.arena.insert(Term::TwoZero);
                    branches.push(at.branch_in(self.arena, entry, &motives, case, ignored));
                }
                continue;
            };
            let LawProof::Cases { cases: scripts, .. } = &law.proof else {
                return Err(unproved());
            };
            let scripts = if member as u32 == own { cases } else { scripts };
            if scripts.len() != at.cases() {
                return Err(unproved());
            }
            let count = frame.telescope.len();
            let rest = others.len() as u32;
            for (case, script) in scripts.iter().enumerate() {
                let value =
                    |arena: &mut TermArena, inner: u32| at.case_value(arena, entry, case, inner);
                let mut telescope = at.case_binders_in(self.arena, entry, &motives, case);
                let between = telescope.len();
                let fields = telescope.len();
                for &other in others {
                    let actuals = rename(self.arena, others, count, *place, other, between, &value);
                    telescope.push(instantiate(self.arena, frame.telescope[other], &actuals));
                }
                let actuals = rename(self.arena, others, count, *place, count, between, &value);
                let mut names: Vec<_> = frame
                    .names
                    .iter()
                    .map(|&name| instantiate(self.arena, name, &actuals))
                    .collect();
                for field in 0..at.arity(case) {
                    names.push(at.field(self.arena, case, field, rest));
                }
                let hypotheses = (0..at.arity(case))
                    .map(|field| at.hypothesis(self.arena, case, field, rest))
                    .collect();
                let companions = (0..at.arity(case))
                    .map(|field| {
                        at.field_member(case, field)
                            .and_then(|of| mutual.get(of as usize).copied().flatten())
                    })
                    .collect();
                let inner = Frame {
                    goal: instantiate(self.arena, frame.goal, &actuals),
                    names,
                    evidence: frame
                        .evidence
                        .iter()
                        .map(|&held| instantiate(self.arena, held, &actuals))
                        .collect(),
                    hypotheses,
                    companions,
                    telescope,
                };
                let bound_again = inner.telescope[fields..].to_vec();
                // A case of another member is reported as its own law's.
                let reported = if member as u32 == own {
                    reported.or(Some(case))
                } else {
                    reported
                };
                let mut proving = Proving {
                    arena: &mut *self.arena,
                    closed: self.closed,
                    definitions: self.definitions,
                    licenses: self.licenses,
                    entries: self.entries,
                    laws: self.laws,
                    quotients: self.quotients,
                    law,
                };
                let mut body = proving.case(inner, script, reported)?;
                for &domain in bound_again.iter().rev() {
                    body = self.arena.insert(Term::Lambda { domain, body });
                }
                branches.push(at.branch_in(self.arena, entry, &motives, case, body));
            }
        }
        let Some(Some(Framed {
            frame,
            place,
            others,
        })) = framed.get(own as usize)
        else {
            return Err(unproved());
        };
        let count = frame.telescope.len();
        let subject = variable(self.arena, count - 1 - place);
        let induction = shape.induct_in(
            self.arena,
            data,
            Level::Constant(0),
            &motives,
            &branches,
            subject,
        );
        let arguments: Vec<_> = others
            .iter()
            .map(|&other| variable(self.arena, count - 1 - other))
            .collect();
        Ok(self.arena.apply_arguments(induction, &arguments))
    }

    /// Proves the frame's goal by quotient induction over one or more distinct
    /// quotient-typed formals (`(formal_slot, quotient_entry)` in argument order).
    ///
    /// For `Strict` goals, peels each quotient formal via `QUOTIENT_IND_PROP`
    /// (binding later variables inside the strict motive). For relevant `Type`
    /// goals, peels each quotient formal via `QUOTIENT_ELIM` with checked
    /// mere-proposition evidence (`mere_proof` + `QUOTIENT_PROP_IS_SET`) while
    /// keeping outer binders outside the motive — avoiding both UIP and
    /// function extensionality. Once every position has been replaced by the
    /// projection of a fresh representative (appended to `frame.names` in
    /// `positions` order), delegates to `Proving::case`.
    pub(super) fn quotient_induction(
        &mut self,
        frame: Frame,
        positions: &[(u32, u32)],
        script: &LawCase,
        reported: Option<usize>,
    ) -> Result<TermHandle, Failure> {
        let unproved = || failure(reported, SearchError::NoProof);
        if positions.is_empty() {
            return Err(unproved());
        }
        let formal_count = self.law.formals.len();
        for (index, &(formal_slot, _)) in positions.iter().enumerate() {
            if formal_slot as usize >= formal_count
                || positions[..index]
                    .iter()
                    .any(|&(earlier, _)| earlier == formal_slot)
            {
                return Err(unproved());
            }
        }
        self.peel_quotient(frame, positions, script, reported)
    }

    fn peel_quotient(
        &mut self,
        frame: Frame,
        positions: &[(u32, u32)],
        script: &LawCase,
        reported: Option<usize>,
    ) -> Result<TermHandle, Failure> {
        let Some((&(formal_slot, quotient_entry), rest)) = positions.split_first() else {
            return self.case(frame, script, reported);
        };
        let unproved = || failure(reported, SearchError::NoProof);
        let mut context = self.closed.clone();
        for &domain in &frame.telescope {
            context = context.extend(domain);
        }
        let family = self
            .quotient_family(context.signature(), quotient_entry)
            .ok_or_else(unproved)?;
        let count = frame.telescope.len();
        let Some(&subject_term) = frame.names.get(formal_slot as usize) else {
            return Err(unproved());
        };
        let Term::Variable(subject_var) = self.arena.get(subject_term) else {
            return Err(unproved());
        };
        let Some(place) = count.checked_sub(subject_var as usize + 1) else {
            return Err(unproved());
        };
        let quotient_ty = constant(self.arena, quotient_entry);
        let mut budget = Budget::new(SEARCH_COMPUTING);
        let quotient_sort =
            proof_admission::infer_type(self.arena, &context, quotient_ty, &mut budget)
                .map_err(|error| failure(reported, error.into()))?;
        if !convertible(
            self.arena,
            &context,
            frame.telescope[place],
            quotient_ty,
            quotient_sort,
            &mut budget,
        )
        .unwrap_or(false)
        {
            return Err(unproved());
        }
        let goal_sort = proof_admission::infer_sort(self.arena, &context, frame.goal, &mut budget)
            .map_err(|error| failure(reported, error.into()))?;

        match goal_sort {
            Sort::Strict(_) => {
                // `Pi` into `Strict` stays `Strict`, so later binders (including
                // quotient-dependent premises) abstract cleanly into the motive
                // without function extensionality.
                let others: Vec<usize> = (place + 1..count).collect();
                let bound = |arena: &mut TermArena, inner: u32| variable(arena, inner as usize);
                let actuals = rename(self.arena, &others, count, place, count, 1, &bound);
                let mut landing = instantiate(self.arena, frame.goal, &actuals);
                for &other in others.iter().rev() {
                    let other_actuals = rename(self.arena, &others, count, place, other, 1, &bound);
                    let domain = instantiate(self.arena, frame.telescope[other], &other_actuals);
                    landing = self.arena.insert(Term::Pi {
                        domain,
                        codomain: landing,
                    });
                }
                let motive_ctx = context.extend(quotient_ty);
                let Sort::Strict(motive_level) =
                    proof_admission::infer_sort(self.arena, &motive_ctx, landing, &mut budget)
                        .map_err(|error| failure(reported, error.into()))?
                else {
                    return Err(unproved());
                };
                let motive = self.arena.insert(Term::Lambda {
                    domain: quotient_ty,
                    body: landing,
                });

                let project_value = |arena: &mut TermArena, inner: u32| {
                    let rep_var = variable(arena, inner as usize);
                    family.project(arena, rep_var)
                };
                let mut inner_telescope = frame.telescope.clone();
                inner_telescope.push(family.carrier);
                let after_rep = inner_telescope.len();
                for &other in &others {
                    let other_actuals =
                        rename(self.arena, &others, count, place, other, 1, &project_value);
                    let domain = instantiate(self.arena, frame.telescope[other], &other_actuals);
                    inner_telescope.push(domain);
                }
                let body_actuals =
                    rename(self.arena, &others, count, place, count, 1, &project_value);
                let mut inner_names: Vec<TermHandle> = frame
                    .names
                    .iter()
                    .map(|&name| instantiate(self.arena, name, &body_actuals))
                    .collect();
                inner_names.push(variable(self.arena, others.len()));
                let inner_evidence: Vec<TermHandle> = frame
                    .evidence
                    .iter()
                    .map(|&held| instantiate(self.arena, held, &body_actuals))
                    .collect();
                let inner_hypotheses: Vec<Option<TermHandle>> = frame
                    .hypotheses
                    .iter()
                    .map(|held| held.map(|held| instantiate(self.arena, held, &body_actuals)))
                    .collect();
                let bound_again = inner_telescope[after_rep..].to_vec();
                let inner_frame = Frame {
                    telescope: inner_telescope,
                    goal: instantiate(self.arena, frame.goal, &body_actuals),
                    names: inner_names,
                    evidence: inner_evidence,
                    hypotheses: inner_hypotheses,
                    companions: frame.companions,
                };
                let mut on_rep = self.peel_quotient(inner_frame, rest, script, reported)?;
                for &domain in bound_again.iter().rev() {
                    on_rep = self.arena.insert(Term::Lambda {
                        domain,
                        body: on_rep,
                    });
                }
                let on_rep = self.arena.insert(Term::Lambda {
                    domain: family.carrier,
                    body: on_rep,
                });
                let subject_handle = variable(self.arena, subject_var as usize);
                let inducted = family.law(
                    self.arena,
                    family.scheme.ind_prop,
                    vec![motive_level],
                    &[motive, on_rep, subject_handle],
                );
                let other_args: Vec<TermHandle> = others
                    .iter()
                    .map(|&other| variable(self.arena, count - 1 - other))
                    .collect();
                Ok(self.arena.apply_arguments(inducted, &other_args))
            }
            Sort::Type(motive_level) => {
                // Keep all other binders in the outer context so `motive(z)` is
                // the bare goal (never a `Pi`), requiring neither UIP nor
                // function extensionality.
                let bound = |arena: &mut TermArena, inner: u32| variable(arena, inner as usize);
                let motive_actuals = rename(self.arena, &[], count, place, count, 1, &bound);
                let motive_body = instantiate(self.arena, frame.goal, &motive_actuals);
                let motive = self.arena.insert(Term::Lambda {
                    domain: quotient_ty,
                    body: motive_body,
                });

                // Require a checked mere-proposition proof for `motive(z)` under `z : Q`.
                let motive_ctx = context.extend(quotient_ty);
                let shifted_evidence: Vec<TermHandle> = frame
                    .evidence
                    .iter()
                    .map(|&held| shift(self.arena, held, 0, 1))
                    .collect();
                let Some(mere_at_z) = self
                    .mere_proof(&motive_ctx, motive_body, &shifted_evidence)
                    .map_err(|error| failure(reported, error))?
                else {
                    return Err(Failure {
                        case: reported,
                        cause: UnprovedCause::NoDerivation,
                        detail: std::sync::Arc::from(
                            "quotient induction into a relevant goal requires checked mere-proposition evidence",
                        ),
                        call: None,
                    });
                };
                let sets_body = family.identity_law(
                    self.arena,
                    family.scheme.prop_is_set,
                    motive_level.clone(),
                    &[motive_body, mere_at_z],
                );
                let sets = self.arena.insert(Term::Lambda {
                    domain: quotient_ty,
                    body: sets_body,
                });

                // Prove `motive(project(rep))` under `frame.telescope ++ [rep : A]`.
                let project_value = |arena: &mut TermArena, inner: u32| {
                    let rep_var = variable(arena, inner as usize);
                    family.project(arena, rep_var)
                };
                let body_actuals = rename(self.arena, &[], count, place, count, 1, &project_value);
                let mut inner_telescope = frame.telescope;
                inner_telescope.push(family.carrier);
                let mut inner_names: Vec<TermHandle> = frame
                    .names
                    .iter()
                    .map(|&name| instantiate(self.arena, name, &body_actuals))
                    .collect();
                inner_names.push(variable(self.arena, 0));
                let inner_evidence: Vec<TermHandle> = frame
                    .evidence
                    .iter()
                    .map(|&held| shift(self.arena, held, 0, 1))
                    .collect();
                let inner_hypotheses: Vec<Option<TermHandle>> = frame
                    .hypotheses
                    .iter()
                    .map(|held| held.map(|held| shift(self.arena, held, 0, 1)))
                    .collect();
                let inner_goal = instantiate(self.arena, frame.goal, &body_actuals);
                let inner_frame = Frame {
                    telescope: inner_telescope,
                    goal: inner_goal,
                    names: inner_names,
                    evidence: inner_evidence,
                    hypotheses: inner_hypotheses,
                    companions: frame.companions,
                };
                let inner_proof = self.peel_quotient(inner_frame, rest, script, reported)?;
                let on_rep = self.arena.insert(Term::Lambda {
                    domain: family.carrier,
                    body: inner_proof,
                });
                let on_rep_ty = self.arena.insert(Term::Pi {
                    domain: family.carrier,
                    codomain: inner_goal,
                });

                // Bind `f := on_rep` once via `(λf. scheme.elim(..., f, coherence(f), subject)) on_rep`
                // so multi-argument quotient induction stays O(k) instead of O(3^k) when
                // typechecked by the kernel.
                let motive_1 = shift(self.arena, motive, 0, 1);
                let sets_1 = shift(self.arena, sets, 0, 1);
                let f_var = variable(self.arena, 0);
                let subject_1 = variable(self.arena, subject_var as usize + 1);

                // Coherence under `frame.telescope ++ [f: on_rep_ty, a: A, b: A, r: R a b]`:
                // `λ(a: A) (b: A) (r: R a b). mere(project b, transport(P, a, b, r, f a), f b)`.
                let f_in_coh = variable(self.arena, 3);
                let var_a = variable(self.arena, 2);
                let var_b = variable(self.arena, 1);
                let var_r = variable(self.arena, 0);
                let proj_b = family.project(self.arena, var_b);
                let motive_4 = shift(self.arena, motive, 0, 4);
                let d_a = self.arena.insert(Term::Apply {
                    function: f_in_coh,
                    argument: var_a,
                });
                let d_b = self.arena.insert(Term::Apply {
                    function: f_in_coh,
                    argument: var_b,
                });
                let transported = family.law(
                    self.arena,
                    family.scheme.transport,
                    vec![motive_level.clone()],
                    &[motive_4, var_a, var_b, var_r, d_a],
                );
                let mut coh_actuals = Vec::with_capacity(count + 1);
                for slot in 0..count {
                    coh_actuals.push(variable(self.arena, count - 1 - slot + 4));
                }
                coh_actuals.push(proj_b);
                let mere_at_proj_b = instantiate(self.arena, mere_at_z, &coh_actuals);
                let coherence_body = self
                    .arena
                    .apply_arguments(mere_at_proj_b, &[transported, d_b]);
                let rel_arg_a = variable(self.arena, 1);
                let rel_arg_b = variable(self.arena, 0);
                let rel_ab = self
                    .arena
                    .apply_arguments(family.relation, &[rel_arg_a, rel_arg_b]);
                let coh_lam_r = self.arena.insert(Term::Lambda {
                    domain: rel_ab,
                    body: coherence_body,
                });
                let coh_lam_b = self.arena.insert(Term::Lambda {
                    domain: family.carrier,
                    body: coh_lam_r,
                });
                let coherence = self.arena.insert(Term::Lambda {
                    domain: family.carrier,
                    body: coh_lam_b,
                });

                let elim_body = family.law(
                    self.arena,
                    family.scheme.elim,
                    vec![motive_level],
                    &[motive_1, sets_1, f_var, coherence, subject_1],
                );
                let share_on_rep = self.arena.insert(Term::Lambda {
                    domain: on_rep_ty,
                    body: elim_body,
                });
                Ok(self.arena.insert(Term::Apply {
                    function: share_on_rep,
                    argument: on_rep,
                }))
            }
        }
    }
}
