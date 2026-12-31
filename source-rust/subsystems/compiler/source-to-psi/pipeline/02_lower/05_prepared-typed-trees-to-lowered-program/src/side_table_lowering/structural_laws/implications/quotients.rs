// Quotient types, projections (`a as Q`), checked evidence (`Quotient::sound`,
// `Quotient::effective`, `Quotient::set_proof`), dependent elimination
// (`Quotient::eliminate`), and point computation (`Quotient::beta`) in
// mathematical `let` definitions (`wiki/spec/proofs/quotients.md`, `#30681`).
//
// Builds directly on the kernel's 20-declaration set-quotient scheme
// (`QuotientScheme`: `quotient`, `project`, `set`, `sound`, `effective`,
// `elim`, `beta`, `box_prop`, `id_sym`, `id_trans`) through allocated handles
// without adding any kernel rules, conversion rules, or executable code.
use super::*;
use mathematical_kernel::{QuotientScheme, infer_sort, infer_type, shift, weak_head_normalize};
use syntax_trees::item::TypeParameterKind;

#[derive(Clone)]
pub(super) struct AppliedQuotient {
    pub(super) carrier_level: Level,
    pub(super) relation_level: Level,
    pub(super) carrier_ty: TermHandle,
    pub(super) relation_ty: TermHandle,
    pub(super) equivalence: Option<SymbolId>,
}

enum QuotientStaticArg<'a> {
    Static(&'a syntax_trees::expression::StaticMachineArgument),
    TypeRef(TypeReferenceHandle),
}

pub(super) enum QuotientOp {
    Sound,
    Effective,
    SetProof,
    Eliminate,
    Beta,
}

pub(super) fn recognize_quotient_op(
    context: &SideTableContext<'_>,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<QuotientOp> {
    let syntax = context.syntax;
    let expressions = &syntax.expressions;
    let target_spelling = call.target.as_str(syntax);
    let parse_member = |name: &str| match name {
        "sound" => Some(QuotientOp::Sound),
        "effective" => Some(QuotientOp::Effective),
        "set_proof" => Some(QuotientOp::SetProof),
        "eliminate" => Some(QuotientOp::Eliminate),
        "beta" => Some(QuotientOp::Beta),
        _ => None,
    };
    if let Some(member) = target_spelling.strip_prefix("Quotient::") {
        return parse_member(member);
    }
    if call.callee.is_valid()
        && let ExpressionNode::Name { members, .. } = expressions.expression(call.callee)
    {
        let path_members = expressions.identifier_path_members(*members);
        if let [.., owner, member] = path_members
            && owner.as_str(syntax) == "Quotient"
        {
            return parse_member(member.as_str(syntax));
        } else if let [joined] = path_members
            && let Some(member) = joined.as_str(syntax).strip_prefix("Quotient::")
        {
            return parse_member(member);
        }
    }
    if call.target_is_static
        && call.receiver.is_valid()
        && let ExpressionNode::Name { members, .. } = expressions.expression(call.receiver)
        && let [owner] = expressions.identifier_path_members(*members)
        && owner.as_str(syntax) == "Quotient"
    {
        return parse_member(target_spelling);
    }
    None
}

pub(super) fn is_quotient_data(context: &SideTableContext<'_>, symbol: SymbolId) -> bool {
    context.item_for_symbol(symbol.raw()).is_some_and(|handle| {
        matches!(
            context.syntax.items.item(handle),
            Item::Data(data) if data.quotient.is_some()
        )
    })
}

impl<'a, 'syntax> Reader<'a, 'syntax> {
    fn ensure_quotient_scheme(&mut self) -> Option<QuotientScheme> {
        self.signature.ensure_quotient_scheme()
    }

    fn apply_scheme(
        &mut self,
        declaration: u32,
        levels: Vec<Level>,
        arguments: &[TermHandle],
    ) -> TermHandle {
        let mut term = self.signature.arena.insert(Term::Constant {
            declaration,
            levels,
        });
        for &argument in arguments {
            term = self.signature.arena.insert(Term::Apply {
                function: term,
                argument,
            });
        }
        term
    }

    fn types_convertible(
        &mut self,
        kernel_ctx: &mathematical_kernel::Context,
        left: TermHandle,
        right: TermHandle,
    ) -> Option<bool> {
        let mut budget = Default::default();
        let sort = infer_sort(&mut self.signature.arena, kernel_ctx, left, &mut budget).ok()?;
        let sort_term = self.signature.arena.insert(Term::Sort(sort));
        mathematical_kernel::convertible(
            &mut self.signature.arena,
            kernel_ctx,
            left,
            right,
            sort_term,
            &mut budget,
        )
        .ok()
    }

    fn resolve_quotient_arg_term(
        &mut self,
        binders: &[Binder<'syntax>],
        arg: &QuotientStaticArg<'_>,
    ) -> Option<TermHandle> {
        match arg {
            QuotientStaticArg::Static(static_arg) => self.static_carrier_type(binders, static_arg),
            QuotientStaticArg::TypeRef(type_ref) => self.reference_ty(binders, *type_ref),
        }
    }

    fn resolve_quotient_arg_level(&self, arg: &QuotientStaticArg<'_>) -> Option<Level> {
        match arg {
            QuotientStaticArg::Static(static_arg) => self.static_level(static_arg),
            QuotientStaticArg::TypeRef(type_ref) => self.reference_level(*type_ref),
        }
    }

    fn lower_quotient_member_type_ref(
        &mut self,
        binders: &[Binder<'syntax>],
        param_terms: &[(SymbolId, TermHandle)],
        reference: TypeReferenceHandle,
    ) -> Option<TermHandle> {
        if let Some(sym) = self
            .context
            .resolved
            .type_symbol(self.context.dense_index, reference)
            && let Some(&(_, term)) = param_terms.iter().find(|&&(param_sym, _)| param_sym == sym)
        {
            return Some(term);
        }
        self.reference_ty(binders, reference)
    }

    fn resolve_quotient_data(
        &mut self,
        binders: &[Binder<'syntax>],
        data_symbol: SymbolId,
        args: &[QuotientStaticArg<'_>],
    ) -> Option<AppliedQuotient> {
        let item_handle = self.context.item_for_symbol(data_symbol.raw())?;
        let Item::Data(data) = self.context.syntax.items.item(item_handle) else {
            return None;
        };
        let quotient = data.quotient.as_ref()?;
        self.ensure_quotient_scheme()?;
        let syntax = self.context.syntax;
        let type_params = syntax.items.type_parameters(data.type_parameters);
        if type_params.len() != args.len() {
            return None;
        }

        let mut param_levels: Vec<(SymbolId, Level)> = Vec::new();
        let mut param_terms: Vec<(SymbolId, TermHandle)> = Vec::new();
        for (parameter, arg) in type_params.iter().zip(args.iter()) {
            let param_sym = self
                .context
                .resolved
                .parameter_symbol(parameter.name.source_span())?;
            let is_level = match parameter.kind {
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference }
                    if type_reference.is_valid() =>
                {
                    self.context
                        .resolved
                        .type_symbol(self.context.dense_index, type_reference)
                        .and_then(|sym| self.context.resolved.intrinsic(sym.raw()))
                        == Some(IntrinsicDeclaration::UniverseLevel)
                }
                _ => false,
            };
            if is_level {
                let level = self.resolve_quotient_arg_level(arg)?;
                param_levels.push((param_sym, level));
            } else {
                let term = self.resolve_quotient_arg_term(binders, arg)?;
                param_terms.push((param_sym, term));
            }
        }

        // Lower carrier in the caller's binder context, resolving generic
        // parameters of the quotient declaration directly to the supplied args.
        let carrier_ty =
            self.lower_quotient_member_type_ref(binders, &param_terms, quotient.carrier)?;
        let kernel_ctx = self.checked_kernel_context(binders)?;
        let Sort::Type(carrier_level) = infer_sort(
            &mut self.signature.arena,
            &kernel_ctx,
            carrier_ty,
            &mut Default::default(),
        )
        .ok()?
        else {
            return None;
        };

        // Lower the exact selected relation term (parameter or named `let`).
        let rel_sym = self.context.resolved.quotient_relation(data_symbol.raw())?;
        let relation_ty = if let Some(&(_, term)) = param_terms
            .iter()
            .find(|&&(param_sym, _)| param_sym == rel_sym)
        {
            if !quotient.relation_arguments.is_empty() {
                return None;
            }
            term
        } else {
            let rel_args = syntax
                .type_references
                .type_reference_handles(quotient.relation_arguments);
            let mut substituted_args = Vec::with_capacity(rel_args.len());
            for &rel_arg_ref in rel_args {
                substituted_args.push(rel_arg_ref);
            }
            // Ensure the named relation definition is lowered into the signature.
            self.instantiate_quotient_relation(
                binders,
                rel_sym,
                &substituted_args,
                &param_levels,
                &param_terms,
            )?
        };

        // Verify `relation_ty : carrier_ty -> carrier_ty -> Type<relation_level>`
        // strictly in the kernel (no fallback to `Identity`).
        let kernel_ctx = self.checked_kernel_context(binders)?;
        let mut budget = Default::default();
        let rel_fn_ty = infer_type(
            &mut self.signature.arena,
            &kernel_ctx,
            relation_ty,
            &mut budget,
        )
        .ok()?;
        let rel_fn_ty = weak_head_normalize(
            &mut self.signature.arena,
            kernel_ctx.signature(),
            rel_fn_ty,
            &mut budget,
        )
        .ok()?;
        let Term::Pi {
            domain: first_domain,
            codomain: first_codomain,
        } = self.signature.arena.get(rel_fn_ty)
        else {
            return None;
        };
        if !self.types_convertible(&kernel_ctx, first_domain, carrier_ty)? {
            return None;
        }
        let ctx_1 = kernel_ctx.extend(first_domain);
        let first_codomain = weak_head_normalize(
            &mut self.signature.arena,
            ctx_1.signature(),
            first_codomain,
            &mut budget,
        )
        .ok()?;
        let Term::Pi {
            domain: second_domain,
            codomain: second_codomain,
        } = self.signature.arena.get(first_codomain)
        else {
            return None;
        };
        let carrier_shifted = shift(&mut self.signature.arena, carrier_ty, 0, 1);
        if !self.types_convertible(&ctx_1, second_domain, carrier_shifted)? {
            return None;
        }
        let ctx_2 = ctx_1.extend(second_domain);
        let second_codomain = weak_head_normalize(
            &mut self.signature.arena,
            ctx_2.signature(),
            second_codomain,
            &mut budget,
        )
        .ok()?;
        let Term::Sort(Sort::Type(relation_level)) = self.signature.arena.get(second_codomain)
        else {
            return None;
        };

        Some(AppliedQuotient {
            carrier_level,
            relation_level,
            carrier_ty,
            relation_ty,
            equivalence: self
                .context
                .resolved
                .quotient_equivalence(data_symbol.raw()),
        })
    }

    fn instantiate_quotient_relation(
        &mut self,
        binders: &[Binder<'syntax>],
        rel_sym: SymbolId,
        rel_arg_refs: &[TypeReferenceHandle],
        param_levels: &[(SymbolId, Level)],
        param_terms: &[(SymbolId, TermHandle)],
    ) -> Option<TermHandle> {
        let position = self.lookup_definition(rel_sym)?;
        let definition = self.definitions[position].1.as_ref()?;
        let definition_index = definition.index;
        let layout: Vec<Parameter> = self.layouts[definition.layout.clone()].to_vec();
        let explicit_count = layout
            .iter()
            .filter(|parameter| !matches!(parameter, Parameter::ImplicitTypeLevel))
            .count();
        if explicit_count != rel_arg_refs.len() {
            return None;
        }
        let mut levels = Vec::new();
        let mut terms = Vec::new();
        let mut arg_iter = rel_arg_refs.iter().copied();
        for parameter in layout {
            match parameter {
                Parameter::Level => {
                    let arg_ref = arg_iter.next()?;
                    let level = self
                        .context
                        .resolved
                        .type_symbol(self.context.dense_index, arg_ref)
                        .and_then(|sym| {
                            param_levels
                                .iter()
                                .find(|&&(p, _)| p == sym)
                                .map(|(_, l)| l.clone())
                        })
                        .or_else(|| self.reference_level(arg_ref))?;
                    levels.push(level);
                }
                Parameter::ImplicitTypeLevel => {
                    levels.push(Level::Constant(0));
                }
                Parameter::SortBinder(_) | Parameter::TermBinder => {
                    let arg_ref = arg_iter.next()?;
                    let term =
                        self.lower_quotient_member_type_ref(binders, param_terms, arg_ref)?;
                    terms.push(term);
                }
            }
        }
        let mut result = self.signature.arena.insert(Term::Constant {
            declaration: definition_index,
            levels,
        });
        for argument in terms {
            result = self.signature.arena.insert(Term::Apply {
                function: result,
                argument,
            });
        }
        Some(result)
    }

    pub(super) fn quotient_type_term(&mut self, applied: &AppliedQuotient) -> TermHandle {
        let scheme = self
            .ensure_quotient_scheme()
            .expect("quotient scheme allocation fits in u32");
        self.apply_scheme(
            scheme.quotient,
            vec![
                applied.carrier_level.clone(),
                applied.relation_level.clone(),
            ],
            &[applied.carrier_ty, applied.relation_ty],
        )
    }

    pub(super) fn named_zero_arg_quotient(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
    ) -> Option<TermHandle> {
        let applied = self.resolve_quotient_data(binders, symbol, &[])?;
        Some(self.quotient_type_term(&applied))
    }

    pub(super) fn instantiate_quotient_static(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        arguments: &[syntax_trees::expression::StaticMachineArgument],
    ) -> Option<TermHandle> {
        let wrapped: Vec<QuotientStaticArg<'_>> =
            arguments.iter().map(QuotientStaticArg::Static).collect();
        let applied = self.resolve_quotient_data(binders, symbol, &wrapped)?;
        Some(self.quotient_type_term(&applied))
    }

    pub(super) fn instantiate_quotient_type_references(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        arguments: &[TypeReferenceHandle],
    ) -> Option<TermHandle> {
        let wrapped: Vec<QuotientStaticArg<'_>> = arguments
            .iter()
            .copied()
            .map(QuotientStaticArg::TypeRef)
            .collect();
        let applied = self.resolve_quotient_data(binders, symbol, &wrapped)?;
        Some(self.quotient_type_term(&applied))
    }

    fn resolve_quotient_type_ref(
        &mut self,
        binders: &[Binder<'syntax>],
        reference: TypeReferenceHandle,
    ) -> Option<AppliedQuotient> {
        let syntax = self.context.syntax;
        let symbol = self
            .context
            .resolved
            .type_symbol(self.context.dense_index, reference)?;
        match syntax.type_references.type_reference(reference) {
            TypeReferenceNode::Named(_) => self.resolve_quotient_data(binders, symbol, &[]),
            TypeReferenceNode::Generic {
                arguments,
                lifetime_arguments,
                ..
            } if lifetime_arguments.is_empty() => {
                let handles = syntax.type_references.type_reference_handles(*arguments);
                let wrapped: Vec<QuotientStaticArg<'_>> = handles
                    .iter()
                    .copied()
                    .map(QuotientStaticArg::TypeRef)
                    .collect();
                self.resolve_quotient_data(binders, symbol, &wrapped)
            }
            TypeReferenceNode::StaticSelection(selection) => {
                if let Some(application) = &selection.application {
                    if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
                        return None;
                    }
                    let wrapped: Vec<QuotientStaticArg<'_>> = application
                        .arguments
                        .iter()
                        .map(QuotientStaticArg::Static)
                        .collect();
                    self.resolve_quotient_data(binders, symbol, &wrapped)
                } else {
                    self.resolve_quotient_data(binders, symbol, &[])
                }
            }
            _ => None,
        }
    }

    fn resolve_quotient_static_arg(
        &mut self,
        binders: &[Binder<'syntax>],
        arg: &syntax_trees::expression::StaticMachineArgument,
    ) -> Option<AppliedQuotient> {
        if arg.type_reference.is_valid() {
            if let Some(applied) = self.resolve_quotient_type_ref(binders, arg.type_reference) {
                return Some(applied);
            }
            // Transparent `let` alias expanding to `QUOTIENT[u, v] A R` (no conformance).
            if let Some(ty_term) = self.reference_ty(binders, arg.type_reference) {
                return self.extract_quotient_from_term(binders, ty_term);
            }
            return None;
        }
        if let Some(symbol) = self
            .context
            .resolved
            .static_argument_symbol(self.context.dense_index, arg)
        {
            if let Some(application) = &arg.application {
                if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
                    return None;
                }
                let wrapped: Vec<QuotientStaticArg<'_>> = application
                    .arguments
                    .iter()
                    .map(QuotientStaticArg::Static)
                    .collect();
                if let Some(applied) = self.resolve_quotient_data(binders, symbol, &wrapped) {
                    return Some(applied);
                }
                if let Some(ty_term) =
                    self.apply_static_type(binders, &arg.path, symbol, &application.arguments)
                {
                    return self.extract_quotient_from_term(binders, ty_term);
                }
                return None;
            }
            if let Some(applied) = self.resolve_quotient_data(binders, symbol, &[]) {
                return Some(applied);
            }
            if let Some(ty_term) = self.named_type_or_variable(binders, symbol) {
                return self.extract_quotient_from_term(binders, ty_term);
            }
        }
        None
    }

    fn extract_quotient_from_term(
        &mut self,
        binders: &[Binder<'syntax>],
        ty_term: TermHandle,
    ) -> Option<AppliedQuotient> {
        let scheme = self.signature.quotients?;
        let kernel_ctx = self.checked_kernel_context(binders)?;
        let mut budget = Default::default();
        let reduced = weak_head_normalize(
            &mut self.signature.arena,
            kernel_ctx.signature(),
            ty_term,
            &mut budget,
        )
        .ok()?;
        let Term::Apply {
            function: head_with_carrier,
            argument: relation_ty,
        } = self.signature.arena.get(reduced)
        else {
            return None;
        };
        let Term::Apply {
            function: head,
            argument: carrier_ty,
        } = self.signature.arena.get(head_with_carrier)
        else {
            return None;
        };
        let Term::Constant {
            declaration,
            levels,
        } = self.signature.arena.get(head)
        else {
            return None;
        };
        if declaration != scheme.quotient {
            return None;
        }
        let [carrier_level, relation_level] = levels.as_slice() else {
            return None;
        };
        Some(AppliedQuotient {
            carrier_level: carrier_level.clone(),
            relation_level: relation_level.clone(),
            carrier_ty,
            relation_ty,
            equivalence: None,
        })
    }

    pub(super) fn quotient_projection(
        &mut self,
        binders: &[Binder<'syntax>],
        cast: &syntax_trees::expression::TableCastExpression,
    ) -> Checked<TermHandle> {
        if cast.form != language_core::cast_form::CastForm::Value || !cast.target_type.is_valid() {
            return Err(Unserved::Expression("named implication proof term").at_machine(self.entry));
        }
        let applied = self
            .resolve_quotient_type_ref(binders, cast.target_type)
            .ok_or_else(|| {
                Unserved::Expression("cast in mathematical definition must target a quotient type")
                    .at_machine(self.entry)
            })?;
        let scheme = self.ensure_quotient_scheme().ok_or_else(|| {
            Unserved::Expression("quotient operations require the set-quotient scheme")
                .at_machine(self.entry)
        })?;
        let representative = self.term(binders, cast.value, Some(applied.carrier_ty), None)?;
        Ok(self.apply_scheme(
            scheme.project,
            vec![applied.carrier_level, applied.relation_level],
            &[applied.carrier_ty, applied.relation_ty, representative],
        ))
    }

    /// Derive checked `[propositional, reflexive, symmetric, transitive]` terms
    /// for `Quotient::effective::<Q>` from the quotient's selected
    /// `MereEquivalence<A, R>` conformance.
    ///
    /// Preserves boxing for squashed relations (`Box<Squash<...>>` via
    /// `QUOTIENT_BOX_PROP`) and refuses any quotient lacking a selected
    /// `MereEquivalence` conformance or whose conformance rows do not match `R`.
    fn derive_effective_evidence(
        &mut self,
        binders: &[Binder<'syntax>],
        applied: &AppliedQuotient,
    ) -> Checked<[TermHandle; 4]> {
        let Some(conf_sym) = applied.equivalence else {
            return Err(Unserved::Expression(
                "Quotient::effective requires a selected MereEquivalence conformance",
            )
            .at_machine(self.entry));
        };
        let is_mere_equivalence = self
            .context
            .resolved
            .conformance_trait(conf_sym)
            .and_then(|trait_sym| self.context.resolved.intrinsic(trait_sym.raw()))
            == Some(IntrinsicDeclaration::MereEquivalence);
        if !is_mere_equivalence {
            return Err(Unserved::Expression(
                "Quotient::effective requires a MereEquivalence conformance with proofs_agree",
            )
            .at_machine(self.entry));
        }
        let conf_handle = self
            .context
            .item_for_symbol(conf_sym.raw())
            .ok_or_else(|| {
                Unserved::Expression("Quotient::effective conformance declaration not found")
                    .at_machine(self.entry)
            })?;
        let Item::Conformance(conformance) = self.context.syntax.items.item(conf_handle) else {
            return Err(Unserved::Expression(
                "Quotient::effective requires a MereEquivalence conformance",
            )
            .at_machine(self.entry));
        };
        let syntax = self.context.syntax;
        let members = syntax.items.conformance_members(conformance.members);
        let mut has_refl = false;
        let mut has_sym = false;
        let mut has_trans = false;
        let mut has_mere = false;
        for member in members {
            if let syntax_trees::item::ConformanceMember::Machine(machine) = member {
                let member_name = machine.name.as_str(syntax);
                if member_name == "reflexive" {
                    has_refl = true;
                } else if member_name == "symmetric" {
                    has_sym = true;
                } else if member_name == "transitive" {
                    has_trans = true;
                } else if member_name == "proofs_agree" {
                    has_mere = true;
                }
            }
        }
        if !(has_refl && has_sym && has_trans && has_mere) {
            return Err(Unserved::Expression(
                "Quotient::effective conformance must implement reflexive, symmetric, transitive, and proofs_agree",
            )
            .at_machine(self.entry));
        }

        // Inspect `R a b` under two carrier binders `a: A, b: A`.
        let a_ty = applied.carrier_ty;
        let a_ty_1 = shift(&mut self.signature.arena, a_ty, 0, 1);
        let a_ty_2 = shift(&mut self.signature.arena, a_ty, 0, 2);
        let r_shifted_2 = shift(&mut self.signature.arena, applied.relation_ty, 0, 2);
        let v1 = self.signature.arena.insert(Term::Variable(1));
        let v0 = self.signature.arena.insert(Term::Variable(0));
        let r_a = self.signature.arena.insert(Term::Apply {
            function: r_shifted_2,
            argument: v1,
        });
        let r_ab = self.signature.arena.insert(Term::Apply {
            function: r_a,
            argument: v0,
        });

        let mut extended_binders = binders.to_vec();
        extended_binders.push(Binder {
            symbol: None,
            pattern_name: None,
            ty: a_ty,
            kind: BinderKind::Parameter,
        });
        extended_binders.push(Binder {
            symbol: None,
            pattern_name: None,
            ty: a_ty_1,
            kind: BinderKind::Parameter,
        });
        let kernel_ctx = self
            .checked_kernel_context(&extended_binders)
            .ok_or_else(|| {
                Unserved::Expression("Quotient::effective needs a checked kernel context")
                    .at_machine(self.entry)
            })?;
        let mut budget = Default::default();
        let r_ab_nf = weak_head_normalize(
            &mut self.signature.arena,
            kernel_ctx.signature(),
            r_ab,
            &mut budget,
        )
        .map_err(|_| {
            Unserved::Expression("Quotient::effective could not normalize relation")
                .at_machine(self.entry)
        })?;

        // Case 1: Boxed squashed relation `Box<Squash<Inner>>` (e.g. `Real::converges`
        // or `Box<Squash<Identity<T>(f(a), f(b))>>`).
        if let Term::Box { ty: strict_inner } = self.signature.arena.get(r_ab_nf) {
            let strict_nf = weak_head_normalize(
                &mut self.signature.arena,
                kernel_ctx.signature(),
                strict_inner,
                &mut budget,
            )
            .map_err(|_| {
                Unserved::Expression("Quotient::effective could not normalize squashed relation")
                    .at_machine(self.entry)
            })?;
            // `propositional := λa b. scheme.box_prop[relation_level] strict_inner`
            let scheme = self.ensure_quotient_scheme().ok_or_else(|| {
                Unserved::Expression("quotient operations require the set-quotient scheme")
                    .at_machine(self.entry)
            })?;
            let box_prop = self.apply_scheme(
                scheme.box_prop,
                vec![applied.relation_level.clone()],
                &[strict_inner],
            );
            let prop_inner = self.signature.arena.insert(Term::Lambda {
                domain: a_ty_1,
                body: box_prop,
            });
            let propositional = self.signature.arena.insert(Term::Lambda {
                domain: a_ty,
                body: prop_inner,
            });

            if let Term::Squash { ty: payload } = self.signature.arena.get(strict_nf) {
                let payload_nf = weak_head_normalize(
                    &mut self.signature.arena,
                    kernel_ctx.signature(),
                    payload,
                    &mut budget,
                )
                .map_err(|_| {
                    Unserved::Expression("Quotient::effective could not normalize squashed payload")
                        .at_machine(self.entry)
                })?;
                if let Term::Id {
                    ty: id_ty,
                    left: id_left,
                    right: id_right,
                } = self.signature.arena.get(payload_nf)
                {
                    let Sort::Type(id_level) =
                        infer_sort(&mut self.signature.arena, &kernel_ctx, id_ty, &mut budget)
                            .map_err(|_| {
                                Unserved::Expression(
                                    "Quotient::effective could not infer identity level",
                                )
                                .at_machine(self.entry)
                            })?
                    else {
                        return Err(Unserved::Expression(
                            "Quotient::effective identity carrier must inhabit Type",
                        )
                        .at_machine(self.entry));
                    };
                    let (reflexive, symmetric, transitive) = self.derive_boxed_squash_id_equiv(
                        a_ty,
                        a_ty_1,
                        a_ty_2,
                        applied.relation_ty,
                        id_level,
                        id_ty,
                        id_left,
                        id_right,
                    )?;
                    return Ok([propositional, reflexive, symmetric, transitive]);
                }
            }
        }

        // Case 2: Direct relevant identity relation `Identity<T>(f(a), f(b))` where
        // `T` is a quotient (so `QUOTIENT_SET` directly proves `propositional`!).
        if let Term::Id {
            ty: id_ty,
            left: id_left,
            right: id_right,
        } = self.signature.arena.get(r_ab_nf)
            && let Some(inner_q) = self.extract_quotient_from_term(&extended_binders, id_ty)
        {
            let Sort::Type(id_level) =
                infer_sort(&mut self.signature.arena, &kernel_ctx, id_ty, &mut budget).map_err(
                    |_| {
                        Unserved::Expression("Quotient::effective could not infer identity level")
                            .at_machine(self.entry)
                    },
                )?
            else {
                return Err(Unserved::Expression(
                    "Quotient::effective identity carrier must inhabit Type",
                )
                .at_machine(self.entry));
            };
            let scheme = self.ensure_quotient_scheme().ok_or_else(|| {
                Unserved::Expression("quotient operations require the set-quotient scheme")
                    .at_machine(self.entry)
            })?;
            let set_term = self.apply_scheme(
                scheme.set,
                vec![inner_q.carrier_level, inner_q.relation_level],
                &[inner_q.carrier_ty, inner_q.relation_ty, id_left, id_right],
            );
            let prop_inner = self.signature.arena.insert(Term::Lambda {
                domain: a_ty_1,
                body: set_term,
            });
            let propositional = self.signature.arena.insert(Term::Lambda {
                domain: a_ty,
                body: prop_inner,
            });
            let (reflexive, symmetric, transitive) = self.derive_direct_id_equiv(
                a_ty,
                a_ty_1,
                a_ty_2,
                applied.relation_ty,
                id_level,
                id_ty,
                id_left,
                id_right,
            )?;
            return Ok([propositional, reflexive, symmetric, transitive]);
        }

        Err(Unserved::Expression(
            "Quotient::effective could not construct checked MereEquivalence evidence for this relation",
        )
        .at_machine(self.entry))
    }

    #[allow(clippy::too_many_arguments)]
    fn derive_direct_id_equiv(
        &mut self,
        a_ty: TermHandle,
        a_ty_1: TermHandle,
        a_ty_2: TermHandle,
        relation_ty: TermHandle,
        id_level: Level,
        id_ty: TermHandle,
        id_left: TermHandle,
        id_right: TermHandle,
    ) -> Checked<(TermHandle, TermHandle, TermHandle)> {
        let scheme = self.ensure_quotient_scheme().ok_or_else(|| {
            Unserved::Expression("quotient operations require the set-quotient scheme")
                .at_machine(self.entry)
        })?;
        // Under `(a: A, b: A)`: `id_left` uses `Var(1)=a`, `id_right` uses `Var(0)=b`.
        // For `reflexive(a: A)`: substitute `b := a` (`Var(0)` under 1 binder).
        let a_var = self.signature.arena.insert(Term::Variable(0));
        let id_ty_aa = mathematical_kernel::substitute(&mut self.signature.arena, id_ty, a_var);
        let id_left_aa = mathematical_kernel::substitute(&mut self.signature.arena, id_left, a_var);
        let refl_body = self.signature.arena.insert(Term::Refl {
            ty: id_ty_aa,
            value: id_left_aa,
        });
        let reflexive = self.signature.arena.insert(Term::Lambda {
            domain: a_ty,
            body: refl_body,
        });

        // For `symmetric(a: A, b: A, r: R a b)`:
        // `scheme.id_sym[id_level] id_ty id_left id_right r` (under 3 binders: a=2, b=1, r=0).
        let r_ab = {
            let r2 = shift(&mut self.signature.arena, relation_ty, 0, 2);
            let va = self.signature.arena.insert(Term::Variable(1));
            let vb = self.signature.arena.insert(Term::Variable(0));
            let ra = self.signature.arena.insert(Term::Apply {
                function: r2,
                argument: va,
            });
            self.signature.arena.insert(Term::Apply {
                function: ra,
                argument: vb,
            })
        };
        let id_ty_3 = shift(&mut self.signature.arena, id_ty, 0, 1);
        let id_left_3 = shift(&mut self.signature.arena, id_left, 0, 1);
        let id_right_3 = shift(&mut self.signature.arena, id_right, 0, 1);
        let r_var = self.signature.arena.insert(Term::Variable(0));
        let sym_body = self.apply_scheme(
            scheme.id_sym,
            vec![id_level.clone()],
            &[id_ty_3, id_left_3, id_right_3, r_var],
        );
        let sym_lam_r = self.signature.arena.insert(Term::Lambda {
            domain: r_ab,
            body: sym_body,
        });
        let sym_lam_b = self.signature.arena.insert(Term::Lambda {
            domain: a_ty_1,
            body: sym_lam_r,
        });
        let symmetric = self.signature.arena.insert(Term::Lambda {
            domain: a_ty,
            body: sym_lam_b,
        });

        // For `transitive(a: A, b: A, c: A, r1: R a b, r2: R b c)`:
        // Under 5 binders `(a=4, b=3, c=2, r1=1, r2=0)`:
        let r_ab_3 = shift(&mut self.signature.arena, r_ab, 0, 1);
        let r_bc_4 = {
            let r4 = shift(&mut self.signature.arena, relation_ty, 0, 4);
            let vb = self.signature.arena.insert(Term::Variable(2));
            let vc = self.signature.arena.insert(Term::Variable(1));
            let rb = self.signature.arena.insert(Term::Apply {
                function: r4,
                argument: vb,
            });
            self.signature.arena.insert(Term::Apply {
                function: rb,
                argument: vc,
            })
        };
        let id_ty_5 = shift(&mut self.signature.arena, id_ty, 0, 3);
        let fa_5 = shift(&mut self.signature.arena, id_left, 0, 3);
        let fb_5 = shift(&mut self.signature.arena, id_right, 0, 3);
        let id_right_outer = shift(&mut self.signature.arena, id_right, 1, 3);
        let vc_5 = self.signature.arena.insert(Term::Variable(2));
        let fc_5 = mathematical_kernel::substitute(&mut self.signature.arena, id_right_outer, vc_5);
        let r1_var = self.signature.arena.insert(Term::Variable(1));
        let r2_var = self.signature.arena.insert(Term::Variable(0));
        let trans_body = self.apply_scheme(
            scheme.id_trans,
            vec![id_level],
            &[id_ty_5, fa_5, fb_5, fc_5, r1_var, r2_var],
        );
        let trans_lam_r2 = self.signature.arena.insert(Term::Lambda {
            domain: r_bc_4,
            body: trans_body,
        });
        let trans_lam_r1 = self.signature.arena.insert(Term::Lambda {
            domain: r_ab_3,
            body: trans_lam_r2,
        });
        let trans_lam_c = self.signature.arena.insert(Term::Lambda {
            domain: a_ty_2,
            body: trans_lam_r1,
        });
        let trans_lam_b = self.signature.arena.insert(Term::Lambda {
            domain: a_ty_1,
            body: trans_lam_c,
        });
        let transitive = self.signature.arena.insert(Term::Lambda {
            domain: a_ty,
            body: trans_lam_b,
        });

        Ok((reflexive, symmetric, transitive))
    }

    #[allow(clippy::too_many_arguments)]
    fn derive_boxed_squash_id_equiv(
        &mut self,
        a_ty: TermHandle,
        a_ty_1: TermHandle,
        a_ty_2: TermHandle,
        relation_ty: TermHandle,
        id_level: Level,
        id_ty: TermHandle,
        id_left: TermHandle,
        id_right: TermHandle,
    ) -> Checked<(TermHandle, TermHandle, TermHandle)> {
        // 1. `reflexive(a: A) = box(squash(refl(id_ty_aa, id_left_aa)))`
        let a_var = self.signature.arena.insert(Term::Variable(0));
        let id_ty_aa = mathematical_kernel::substitute(&mut self.signature.arena, id_ty, a_var);
        let id_left_aa = mathematical_kernel::substitute(&mut self.signature.arena, id_left, a_var);
        let id_aa = self.signature.arena.insert(Term::Id {
            ty: id_ty_aa,
            left: id_left_aa,
            right: id_left_aa,
        });
        let refl_aa = self.signature.arena.insert(Term::Refl {
            ty: id_ty_aa,
            value: id_left_aa,
        });
        let sq_refl = self.signature.arena.insert(Term::SquashIntro {
            ty: id_aa,
            value: refl_aa,
        });
        let sq_id_aa = self.signature.arena.insert(Term::Squash { ty: id_aa });
        let box_refl = self.signature.arena.insert(Term::BoxIntro {
            ty: sq_id_aa,
            value: sq_refl,
        });
        let reflexive = self.signature.arena.insert(Term::Lambda {
            domain: a_ty,
            body: box_refl,
        });

        // Helper: `unbox(term)` into `strict_ty`.
        let unbox_to = |arena: &mut mathematical_kernel::TermArena,
                        box_ty: TermHandle,
                        strict_ty: TermHandle,
                        scrutinee: TermHandle| {
            let strict_1 = shift(arena, strict_ty, 0, 1);
            let motive = arena.insert(Term::Lambda {
                domain: box_ty,
                body: strict_1,
            });
            let v0 = arena.insert(Term::Variable(0));
            let body = arena.insert(Term::Lambda {
                domain: strict_ty,
                body: v0,
            });
            arena.insert(Term::BoxEliminate {
                motive,
                body,
                scrutinee,
            })
        };

        // 2. `symmetric(a: A, b: A, r: Box(Squash(Id(id_ty, f a, f b))))`
        let r_ab = {
            let r2 = shift(&mut self.signature.arena, relation_ty, 0, 2);
            let va = self.signature.arena.insert(Term::Variable(1));
            let vb = self.signature.arena.insert(Term::Variable(0));
            let ra = self.signature.arena.insert(Term::Apply {
                function: r2,
                argument: va,
            });
            self.signature.arena.insert(Term::Apply {
                function: ra,
                argument: vb,
            })
        };
        let id_ty_3 = shift(&mut self.signature.arena, id_ty, 0, 1);
        let fa_3 = shift(&mut self.signature.arena, id_left, 0, 1);
        let fb_3 = shift(&mut self.signature.arena, id_right, 0, 1);
        let id_ab_3 = self.signature.arena.insert(Term::Id {
            ty: id_ty_3,
            left: fa_3,
            right: fb_3,
        });
        let id_ba_3 = self.signature.arena.insert(Term::Id {
            ty: id_ty_3,
            left: fb_3,
            right: fa_3,
        });
        let sq_ab_3 = self.signature.arena.insert(Term::Squash { ty: id_ab_3 });
        let sq_ba_3 = self.signature.arena.insert(Term::Squash { ty: id_ba_3 });
        let box_ab_3 = self.signature.arena.insert(Term::Box { ty: sq_ab_3 });
        let r_var = self.signature.arena.insert(Term::Variable(0));
        let unboxed_r = unbox_to(&mut self.signature.arena, box_ab_3, sq_ab_3, r_var);
        let id_ty_4 = shift(&mut self.signature.arena, id_ty_3, 0, 1);
        let fa_4 = shift(&mut self.signature.arena, fa_3, 0, 1);
        let fb_4 = shift(&mut self.signature.arena, fb_3, 0, 1);
        let id_ba_4 = shift(&mut self.signature.arena, id_ba_3, 0, 1);
        let e_var = self.signature.arena.insert(Term::Variable(0));
        let scheme = self.ensure_quotient_scheme().ok_or_else(|| {
            Unserved::Expression("quotient operations require the set-quotient scheme")
                .at_machine(self.entry)
        })?;
        let sym_id = self.apply_scheme(
            scheme.id_sym,
            vec![id_level.clone()],
            &[id_ty_4, fa_4, fb_4, e_var],
        );
        let sq_sym_id = self.signature.arena.insert(Term::SquashIntro {
            ty: id_ba_4,
            value: sym_id,
        });
        let sym_case = self.signature.arena.insert(Term::Lambda {
            domain: id_ab_3,
            body: sq_sym_id,
        });
        let opened_sym = self.signature.arena.insert(Term::SquashEliminate {
            proposition: sq_ba_3,
            function: sym_case,
            scrutinee: unboxed_r,
        });
        let boxed_sym = self.signature.arena.insert(Term::BoxIntro {
            ty: sq_ba_3,
            value: opened_sym,
        });
        let sym_lam_r = self.signature.arena.insert(Term::Lambda {
            domain: r_ab,
            body: boxed_sym,
        });
        let sym_lam_b = self.signature.arena.insert(Term::Lambda {
            domain: a_ty_1,
            body: sym_lam_r,
        });
        let symmetric = self.signature.arena.insert(Term::Lambda {
            domain: a_ty,
            body: sym_lam_b,
        });

        // 3. `transitive(a: A, b: A, c: A, r1: R a b, r2: R b c)`
        let r_ab_3 = shift(&mut self.signature.arena, r_ab, 0, 1);
        let r_bc_4 = {
            let r4 = shift(&mut self.signature.arena, relation_ty, 0, 4);
            let vb = self.signature.arena.insert(Term::Variable(2));
            let vc = self.signature.arena.insert(Term::Variable(1));
            let rb = self.signature.arena.insert(Term::Apply {
                function: r4,
                argument: vb,
            });
            self.signature.arena.insert(Term::Apply {
                function: rb,
                argument: vc,
            })
        };
        let id_ty_5 = shift(&mut self.signature.arena, id_ty, 0, 3);
        let fa_5 = shift(&mut self.signature.arena, id_left, 0, 3);
        let fb_5 = shift(&mut self.signature.arena, id_right, 0, 3);
        let id_right_outer = shift(&mut self.signature.arena, id_right, 1, 3);
        let vc_5 = self.signature.arena.insert(Term::Variable(2));
        let fc_5 = mathematical_kernel::substitute(&mut self.signature.arena, id_right_outer, vc_5);
        let id_ab_5 = self.signature.arena.insert(Term::Id {
            ty: id_ty_5,
            left: fa_5,
            right: fb_5,
        });
        let id_bc_5 = self.signature.arena.insert(Term::Id {
            ty: id_ty_5,
            left: fb_5,
            right: fc_5,
        });
        let id_ac_5 = self.signature.arena.insert(Term::Id {
            ty: id_ty_5,
            left: fa_5,
            right: fc_5,
        });
        let sq_ab_5 = self.signature.arena.insert(Term::Squash { ty: id_ab_5 });
        let sq_bc_5 = self.signature.arena.insert(Term::Squash { ty: id_bc_5 });
        let sq_ac_5 = self.signature.arena.insert(Term::Squash { ty: id_ac_5 });
        let box_ab_5 = self.signature.arena.insert(Term::Box { ty: sq_ab_5 });
        let box_bc_5 = self.signature.arena.insert(Term::Box { ty: sq_bc_5 });
        let r1_var = self.signature.arena.insert(Term::Variable(1));
        let unboxed_r1 = unbox_to(&mut self.signature.arena, box_ab_5, sq_ab_5, r1_var);

        // Under outer squash elim (`e1: id_ab_5`, depth 6: `r2` is `Var(1)`):
        let sq_bc_6 = shift(&mut self.signature.arena, sq_bc_5, 0, 1);
        let box_bc_6 = shift(&mut self.signature.arena, box_bc_5, 0, 1);
        let id_bc_6 = shift(&mut self.signature.arena, id_bc_5, 0, 1);
        let sq_ac_6 = shift(&mut self.signature.arena, sq_ac_5, 0, 1);
        let r2_at_6 = self.signature.arena.insert(Term::Variable(1));
        let unboxed_r2 = unbox_to(&mut self.signature.arena, box_bc_6, sq_bc_6, r2_at_6);

        // Under inner squash elim (`e2: id_bc_6`, depth 7: `e1` is `Var(1)`, `e2` is `Var(0)`):
        let id_ty_7 = shift(&mut self.signature.arena, id_ty_5, 0, 2);
        let fa_7 = shift(&mut self.signature.arena, fa_5, 0, 2);
        let fb_7 = shift(&mut self.signature.arena, fb_5, 0, 2);
        let fc_7 = shift(&mut self.signature.arena, fc_5, 0, 2);
        let id_ac_7 = shift(&mut self.signature.arena, id_ac_5, 0, 2);
        let e1_var = self.signature.arena.insert(Term::Variable(1));
        let e2_var = self.signature.arena.insert(Term::Variable(0));
        let trans_id = self.apply_scheme(
            scheme.id_trans,
            vec![id_level],
            &[id_ty_7, fa_7, fb_7, fc_7, e1_var, e2_var],
        );
        let sq_trans_id = self.signature.arena.insert(Term::SquashIntro {
            ty: id_ac_7,
            value: trans_id,
        });
        let inner_case = self.signature.arena.insert(Term::Lambda {
            domain: id_bc_6,
            body: sq_trans_id,
        });
        let opened_r2 = self.signature.arena.insert(Term::SquashEliminate {
            proposition: sq_ac_6,
            function: inner_case,
            scrutinee: unboxed_r2,
        });
        let outer_case = self.signature.arena.insert(Term::Lambda {
            domain: id_ab_5,
            body: opened_r2,
        });
        let opened_r1 = self.signature.arena.insert(Term::SquashEliminate {
            proposition: sq_ac_5,
            function: outer_case,
            scrutinee: unboxed_r1,
        });
        let boxed_trans = self.signature.arena.insert(Term::BoxIntro {
            ty: sq_ac_5,
            value: opened_r1,
        });
        let trans_lam_r2 = self.signature.arena.insert(Term::Lambda {
            domain: r_bc_4,
            body: boxed_trans,
        });
        let trans_lam_r1 = self.signature.arena.insert(Term::Lambda {
            domain: r_ab_3,
            body: trans_lam_r2,
        });
        let trans_lam_c = self.signature.arena.insert(Term::Lambda {
            domain: a_ty_2,
            body: trans_lam_r1,
        });
        let trans_lam_b = self.signature.arena.insert(Term::Lambda {
            domain: a_ty_1,
            body: trans_lam_c,
        });
        let transitive = self.signature.arena.insert(Term::Lambda {
            domain: a_ty,
            body: trans_lam_b,
        });

        Ok((reflexive, symmetric, transitive))
    }

    fn infer_motive_level(
        &mut self,
        binders: &[Binder<'syntax>],
        motive: TermHandle,
        quotient_ty: TermHandle,
    ) -> Checked<Level> {
        let kernel_ctx = self.checked_kernel_context(binders).ok_or_else(|| {
            Unserved::Expression("Quotient::eliminate needs a checked kernel context")
                .at_machine(self.entry)
        })?;
        let mut budget = Default::default();
        let motive_ty = infer_type(&mut self.signature.arena, &kernel_ctx, motive, &mut budget)
            .map_err(|_| {
                Unserved::Expression("Quotient::eliminate motive is not well-typed")
                    .at_machine(self.entry)
            })?;
        let motive_ty = weak_head_normalize(
            &mut self.signature.arena,
            kernel_ctx.signature(),
            motive_ty,
            &mut budget,
        )
        .map_err(|_| {
            Unserved::Expression("Quotient::eliminate motive could not be normalized")
                .at_machine(self.entry)
        })?;
        let Term::Pi { domain, codomain } = self.signature.arena.get(motive_ty) else {
            return Err(Unserved::Expression(
                "Quotient::eliminate motive must be a family `Q -> Type<w>`",
            )
            .at_machine(self.entry));
        };
        if !self
            .types_convertible(&kernel_ctx, domain, quotient_ty)
            .unwrap_or(false)
        {
            return Err(Unserved::Expression(
                "Quotient::eliminate motive domain does not match quotient type",
            )
            .at_machine(self.entry));
        }
        let body_ctx = kernel_ctx.extend(domain);
        let codomain_nf = weak_head_normalize(
            &mut self.signature.arena,
            body_ctx.signature(),
            codomain,
            &mut budget,
        )
        .map_err(|_| {
            Unserved::Expression("Quotient::eliminate motive codomain could not be normalized")
                .at_machine(self.entry)
        })?;
        let Term::Sort(Sort::Type(motive_level)) = self.signature.arena.get(codomain_nf) else {
            return Err(Unserved::Expression(
                "Quotient::eliminate motive must target `Type<w>` (use `Box` for `Strict` goals)",
            )
            .at_machine(self.entry));
        };
        Ok(motive_level)
    }

    pub(super) fn quotient_evidence_call(
        &mut self,
        binders: &[Binder<'syntax>],
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Option<Checked<TermHandle>> {
        let op = recognize_quotient_op(self.context, call)?;
        let Some(scheme) = self.ensure_quotient_scheme() else {
            return Some(Err(Unserved::Expression(
                "quotient operations require the set-quotient scheme",
            )
            .at_machine(self.entry)));
        };
        let expressions = &self.context.syntax.expressions;
        let static_args: &[syntax_trees::expression::StaticMachineArgument] =
            if !call.machine_arguments.is_empty() {
                &call.machine_arguments
            } else if call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(application),
                    ..
                } = expressions.expression(call.callee)
            {
                &application.arguments
            } else {
                &[]
            };
        let args = expressions.expression_handles(call.arguments);

        match op {
            QuotientOp::Sound => {
                Some(self.lower_quotient_sound(scheme, binders, static_args, args))
            }
            QuotientOp::Effective => {
                Some(self.lower_quotient_effective(scheme, binders, static_args, args))
            }
            QuotientOp::SetProof => {
                Some(self.lower_quotient_set_proof(scheme, binders, static_args, args))
            }
            QuotientOp::Eliminate => {
                Some(self.lower_quotient_eliminate(scheme, binders, static_args, args))
            }
            QuotientOp::Beta => Some(self.lower_quotient_beta(scheme, binders, static_args, args)),
        }
    }

    fn lower_quotient_sound(
        &mut self,
        scheme: QuotientScheme,
        binders: &[Binder<'syntax>],
        static_args: &[syntax_trees::expression::StaticMachineArgument],
        args: &[ExpressionHandle],
    ) -> Checked<TermHandle> {
        let [q_arg] = static_args else {
            return Err(Unserved::Expression(
                "Quotient::sound requires an explicit quotient `::<Q>`",
            )
            .at_machine(self.entry));
        };
        let [a_expr, b_expr, rel_expr] = args else {
            return Err(Unserved::Expression(
                "Quotient::sound requires 3 arguments: `(a, b, related)`",
            )
            .at_machine(self.entry));
        };
        let applied = self
            .resolve_quotient_static_arg(binders, q_arg)
            .ok_or_else(|| {
                Unserved::Expression("Quotient::sound target is not a checked quotient type")
                    .at_machine(self.entry)
            })?;
        let a_term = self.term(binders, *a_expr, Some(applied.carrier_ty), None)?;
        let b_term = self.term(binders, *b_expr, Some(applied.carrier_ty), None)?;
        let rel_term = self.term(binders, *rel_expr, None, None)?;
        Ok(self.apply_scheme(
            scheme.sound,
            vec![applied.carrier_level, applied.relation_level],
            &[
                applied.carrier_ty,
                applied.relation_ty,
                a_term,
                b_term,
                rel_term,
            ],
        ))
    }

    fn lower_quotient_set_proof(
        &mut self,
        scheme: QuotientScheme,
        binders: &[Binder<'syntax>],
        static_args: &[syntax_trees::expression::StaticMachineArgument],
        args: &[ExpressionHandle],
    ) -> Checked<TermHandle> {
        let [q_arg] = static_args else {
            return Err(Unserved::Expression(
                "Quotient::set_proof requires an explicit quotient `::<Q>`",
            )
            .at_machine(self.entry));
        };
        if !args.is_empty() {
            return Err(
                Unserved::Expression("Quotient::set_proof takes no value arguments")
                    .at_machine(self.entry),
            );
        }
        let applied = self
            .resolve_quotient_static_arg(binders, q_arg)
            .ok_or_else(|| {
                Unserved::Expression("Quotient::set_proof target is not a checked quotient type")
                    .at_machine(self.entry)
            })?;
        Ok(self.apply_scheme(
            scheme.set,
            vec![applied.carrier_level, applied.relation_level],
            &[applied.carrier_ty, applied.relation_ty],
        ))
    }

    fn lower_quotient_effective(
        &mut self,
        scheme: QuotientScheme,
        binders: &[Binder<'syntax>],
        static_args: &[syntax_trees::expression::StaticMachineArgument],
        args: &[ExpressionHandle],
    ) -> Checked<TermHandle> {
        let [q_arg] = static_args else {
            return Err(Unserved::Expression(
                "Quotient::effective requires an explicit quotient `::<Q>`",
            )
            .at_machine(self.entry));
        };
        let [a_expr, b_expr, same_expr] = args else {
            return Err(Unserved::Expression(
                "Quotient::effective requires 3 arguments: `(a, b, same)`",
            )
            .at_machine(self.entry));
        };
        let applied = self
            .resolve_quotient_static_arg(binders, q_arg)
            .ok_or_else(|| {
                Unserved::Expression("Quotient::effective target is not a checked quotient type")
                    .at_machine(self.entry)
            })?;
        let [propositional, reflexive, symmetric, transitive] =
            self.derive_effective_evidence(binders, &applied)?;
        let a_term = self.term(binders, *a_expr, Some(applied.carrier_ty), None)?;
        let b_term = self.term(binders, *b_expr, Some(applied.carrier_ty), None)?;
        let same_term = self.term(binders, *same_expr, None, None)?;
        Ok(self.apply_scheme(
            scheme.effective,
            vec![applied.carrier_level, applied.relation_level],
            &[
                applied.carrier_ty,
                applied.relation_ty,
                propositional,
                reflexive,
                symmetric,
                transitive,
                a_term,
                b_term,
                same_term,
            ],
        ))
    }

    fn lower_quotient_eliminate(
        &mut self,
        scheme: QuotientScheme,
        binders: &[Binder<'syntax>],
        static_args: &[syntax_trees::expression::StaticMachineArgument],
        args: &[ExpressionHandle],
    ) -> Checked<TermHandle> {
        let [
            value_expr,
            motive_expr,
            sets_expr,
            on_rep_expr,
            coherence_expr,
        ] = args
        else {
            return Err(Unserved::Expression(
                "Quotient::eliminate requires 5 arguments: `(value, motive, sets, on_representative, coherence)`",
            )
            .at_machine(self.entry));
        };
        let value_term = self.term(binders, *value_expr, None, None)?;
        let kernel_ctx = self.checked_kernel_context(binders).ok_or_else(|| {
            Unserved::Expression("Quotient::eliminate needs a checked kernel context")
                .at_machine(self.entry)
        })?;
        let value_ty = infer_type(
            &mut self.signature.arena,
            &kernel_ctx,
            value_term,
            &mut Default::default(),
        )
        .map_err(|_| {
            Unserved::Expression("Quotient::eliminate subject is not well-typed")
                .at_machine(self.entry)
        })?;
        let applied = match static_args {
            [] => self
                .extract_quotient_from_term(binders, value_ty)
                .ok_or_else(|| {
                    Unserved::Expression(
                        "Quotient::eliminate could not infer a quotient type from its subject",
                    )
                    .at_machine(self.entry)
                })?,
            [q_arg] => {
                let explicit = self
                    .resolve_quotient_static_arg(binders, q_arg)
                    .ok_or_else(|| {
                        Unserved::Expression(
                            "Quotient::eliminate explicit target is not a checked quotient type",
                        )
                        .at_machine(self.entry)
                    })?;
                let explicit_ty = self.quotient_type_term(&explicit);
                let check_ctx = self.checked_kernel_context(binders).ok_or_else(|| {
                    Unserved::Expression("Quotient::eliminate needs a checked kernel context")
                        .at_machine(self.entry)
                })?;
                if !self
                    .types_convertible(&check_ctx, value_ty, explicit_ty)
                    .unwrap_or(false)
                {
                    return Err(Unserved::Expression(
                        "Quotient::eliminate subject type disagrees with explicit quotient `::<Q>`",
                    )
                    .at_machine(self.entry));
                }
                explicit
            }
            _ => {
                return Err(Unserved::Expression(
                    "Quotient::eliminate accepts at most one explicit quotient argument `::<Q>`",
                )
                .at_machine(self.entry));
            }
        };
        let quotient_ty = self.quotient_type_term(&applied);
        let motive_term = self.term(binders, *motive_expr, None, None)?;
        let motive_level = self.infer_motive_level(binders, motive_term, quotient_ty)?;
        let sets_term = self.term(binders, *sets_expr, None, None)?;
        let on_rep_term = self.term(binders, *on_rep_expr, None, None)?;
        let coherence_term = self.term(binders, *coherence_expr, None, None)?;
        Ok(self.apply_scheme(
            scheme.elim,
            vec![applied.carrier_level, applied.relation_level, motive_level],
            &[
                applied.carrier_ty,
                applied.relation_ty,
                motive_term,
                sets_term,
                on_rep_term,
                coherence_term,
                value_term,
            ],
        ))
    }

    fn lower_quotient_beta(
        &mut self,
        scheme: QuotientScheme,
        binders: &[Binder<'syntax>],
        static_args: &[syntax_trees::expression::StaticMachineArgument],
        args: &[ExpressionHandle],
    ) -> Checked<TermHandle> {
        let [q_arg] = static_args else {
            return Err(Unserved::Expression(
                "Quotient::beta requires an explicit quotient `::<Q>`",
            )
            .at_machine(self.entry));
        };
        let [
            rep_expr,
            motive_expr,
            sets_expr,
            on_rep_expr,
            coherence_expr,
        ] = args
        else {
            return Err(Unserved::Expression(
                "Quotient::beta requires 5 arguments: `(a, motive, sets, on_representative, coherence)`",
            )
            .at_machine(self.entry));
        };
        let applied = self
            .resolve_quotient_static_arg(binders, q_arg)
            .ok_or_else(|| {
                Unserved::Expression("Quotient::beta target is not a checked quotient type")
                    .at_machine(self.entry)
            })?;
        let quotient_ty = self.quotient_type_term(&applied);
        let rep_term = self.term(binders, *rep_expr, Some(applied.carrier_ty), None)?;
        let motive_term = self.term(binders, *motive_expr, None, None)?;
        let motive_level = self.infer_motive_level(binders, motive_term, quotient_ty)?;
        let sets_term = self.term(binders, *sets_expr, None, None)?;
        let on_rep_term = self.term(binders, *on_rep_expr, None, None)?;
        let coherence_term = self.term(binders, *coherence_expr, None, None)?;
        Ok(self.apply_scheme(
            scheme.beta,
            vec![applied.carrier_level, applied.relation_level, motive_level],
            &[
                applied.carrier_ty,
                applied.relation_ty,
                motive_term,
                sets_term,
                on_rep_term,
                coherence_term,
                rep_term,
            ],
        ))
    }
}
