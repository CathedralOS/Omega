// Dependent mathematical records elaborated as single-constructor native
// inductive families with recursor-backed projections and checked `requires`.
use super::*;
use mathematical_kernel::{TermArena, declare_inductive_family, instantiate_levels, substitute};
use syntax_trees::expression::TableStructLiteral;
use syntax_trees::item::{DataMember, DataProperties, ProofFact, TypeParameterKind};

pub(super) struct DependentRecordField<'syntax> {
    pub(super) name: &'syntax str,
    pub(super) ty: TermHandle,
    pub(super) sort: Sort,
    pub(super) is_requires: bool,
}

pub(super) struct DependentRecord<'syntax> {
    pub(super) symbol: SymbolId,
    pub(super) first: u32,
    pub(super) level_arity: u32,
    pub(super) param_layout: std::ops::Range<usize>,
    pub(super) num_params: u32,
    pub(super) fields: Vec<DependentRecordField<'syntax>>,
    pub(super) authored_field_count: usize,
}

pub(super) struct AppliedRecord {
    pub(super) record: usize,
    pub(super) symbol: SymbolId,
    pub(super) first: u32,
    pub(super) levels: Vec<Level>,
    pub(super) arguments: Vec<TermHandle>,
}

fn level_at_most(left: &Level, right: &Level) -> bool {
    if left == right {
        return true;
    }
    match (left, right) {
        (Level::Constant(0), _) => true,
        (Level::Constant(a), Level::Constant(b)) => a <= b,
        (Level::Constant(a), Level::Successor(inner)) if *a > 0 => {
            level_at_most(&Level::Constant(a - 1), inner)
        }
        (_, Level::Successor(inner)) => level_at_most(left, inner),
        (Level::Maximum(a, b), _) => level_at_most(a, right) && level_at_most(b, right),
        (_, Level::Maximum(a, b)) => level_at_most(left, a) || level_at_most(left, b),
        _ => false,
    }
}

fn simplify_max_level(left: Level, right: Level) -> Level {
    if level_at_most(&left, &right) {
        right
    } else if level_at_most(&right, &left) {
        left
    } else {
        Level::Maximum(Box::new(left), Box::new(right))
    }
}

/// Instantiate a closed telescope template (with `levels.len()` level params and
/// `substitutions.len()` bound variables `[v_0, ..., v_{K-1}]` where `v_0` is
/// outermost de Bruijn `K-1` and `v_{K-1}` is innermost `0`) into the caller's
/// context where every entry of `substitutions` already lives.
fn instantiate_telescope(
    arena: &mut TermArena,
    template: TermHandle,
    levels: &[Level],
    substitutions: &[TermHandle],
) -> Option<TermHandle> {
    let mut current = if levels.is_empty() {
        template
    } else {
        instantiate_levels(arena, template, levels).ok()?
    };
    for (index, &value) in substitutions.iter().enumerate().rev() {
        let shifted = if index == 0 {
            value
        } else {
            shift(arena, value, 0, u32::try_from(index).ok()?)
        };
        current = substitute(arena, current, shifted);
    }
    Some(current)
}

impl<'syntax> Reader<'_, 'syntax> {
    pub(super) fn dependent_record(&mut self, symbol: SymbolId) -> Option<usize> {
        if let Some(existing) = self
            .records
            .iter()
            .position(|record| record.symbol == symbol)
        {
            return Some(existing);
        }
        let context = self.context;
        let syntax = context.syntax;
        let Item::Data(data) = syntax.items.item(context.item_for_symbol(symbol.raw())?) else {
            return None;
        };
        if data.supply_mode != language_core::DataSupplyMode::CheckedShape
            || data.generic_instance.is_some()
            || data.quotient.is_some()
            || data.access_policy.is_some()
            || !data.lifetime_parameters.is_empty()
            || data.properties != DataProperties::default()
        {
            return None;
        }
        let members = syntax.items.data_members(data.members);
        if members
            .iter()
            .any(|member| !matches!(member, DataMember::Field(_)))
        {
            return None;
        }
        // Save the enclosing mathematical definition's level/binder context while
        // lowering the record's own closed telescope.
        let saved_levels = std::mem::take(self.levels);
        let saved_sort_binders = std::mem::take(self.sort_binders);
        let saved_scope = self.scope.take();
        let saved_layouts_len = self.layouts.len();
        let saved_decls_len = self.signature.declarations.len();
        let saved_entries_len = self.signature.entries.len();

        let result = self.build_dependent_record(symbol, data);

        *self.levels = saved_levels;
        *self.sort_binders = saved_sort_binders;
        self.scope = saved_scope;
        if result.is_none() {
            self.layouts.truncate(saved_layouts_len);
            self.signature.declarations.truncate(saved_decls_len);
            self.signature.entries.truncate(saved_entries_len);
        }
        result
    }

    fn build_dependent_record(
        &mut self,
        symbol: SymbolId,
        data: &'syntax syntax_trees::item::DataDefinition,
    ) -> Option<usize> {
        let context = self.context;
        let syntax = context.syntax;
        let type_parameters = syntax.items.type_parameters(data.type_parameters);
        let layout_start = self.layouts.len();
        let mut rec_binders: Vec<Binder<'syntax>> = Vec::new();
        let mut param_types: Vec<TermHandle> = Vec::new();
        for parameter in type_parameters {
            if parameter.bounds != DataProperties::default() {
                return None;
            }
            let param_sym = context
                .resolved
                .parameter_symbol(parameter.name.source_span())?;
            let param_name = parameter.name.as_str(syntax);
            match &parameter.kind {
                TypeParameterKind::Type => {
                    let level_index = u32::try_from(self.levels.len()).ok()?;
                    self.levels.push(param_sym);
                    let sort = Sort::Type(Level::Parameter(level_index));
                    self.sort_binders.push((param_sym, sort.level()));
                    let sort_term = self.signature.arena.insert(Term::Sort(sort));
                    param_types.push(sort_term);
                    rec_binders.push(Binder {
                        symbol: Some(param_sym),
                        pattern_name: Some(param_name),
                        ty: sort_term,
                        kind: BinderKind::Parameter,
                    });
                    self.layouts.push(Parameter::ImplicitTypeLevel);
                }
                TypeParameterKind::Value { type_reference } => {
                    let domain_sym = context
                        .resolved
                        .type_symbol(context.dense_index, *type_reference);
                    match domain_sym.and_then(|sym| context.resolved.intrinsic(sym.raw())) {
                        Some(IntrinsicDeclaration::UniverseLevel) => {
                            self.levels.push(param_sym);
                            self.layouts.push(Parameter::Level);
                        }
                        Some(
                            intrinsic @ (IntrinsicDeclaration::TypeWitness
                            | IntrinsicDeclaration::Strict),
                        ) => {
                            let sort = self.sort(*type_reference, intrinsic)?;
                            let level_index = match sort.level_ref() {
                                Level::Parameter(index) => Some(*index),
                                _ => None,
                            };
                            self.sort_binders.push((param_sym, sort.level()));
                            let sort_term = self.signature.arena.insert(Term::Sort(sort));
                            param_types.push(sort_term);
                            rec_binders.push(Binder {
                                symbol: Some(param_sym),
                                pattern_name: Some(param_name),
                                ty: sort_term,
                                kind: BinderKind::Parameter,
                            });
                            self.layouts.push(Parameter::SortBinder(level_index));
                        }
                        _ => {
                            let ty = self.reference_ty(&rec_binders, *type_reference)?;
                            param_types.push(ty);
                            rec_binders.push(Binder {
                                symbol: Some(param_sym),
                                pattern_name: Some(param_name),
                                ty,
                                kind: BinderKind::Parameter,
                            });
                            self.layouts.push(Parameter::TermBinder);
                        }
                    }
                }
                TypeParameterKind::Proposition {
                    contract: Some(prop_sig),
                } => {
                    let prop_ty = self.proposition_signature_ty(&mut rec_binders, prop_sig)?;
                    param_types.push(prop_ty);
                    rec_binders.push(Binder {
                        symbol: Some(param_sym),
                        pattern_name: Some(param_name),
                        ty: prop_ty,
                        kind: BinderKind::Parameter,
                    });
                    self.layouts.push(Parameter::TermBinder);
                }
                TypeParameterKind::Implementation
                | TypeParameterKind::Const { .. }
                | TypeParameterKind::Proof { .. }
                | TypeParameterKind::Machine { .. }
                | TypeParameterKind::Proposition { contract: None }
                | TypeParameterKind::SomeType => return None,
            }
        }
        let param_layout = layout_start..self.layouts.len();
        let level_arity = u32::try_from(self.levels.len()).ok()?;
        let num_params = u32::try_from(param_types.len()).ok()?;

        let mut fields: Vec<DependentRecordField<'syntax>> = Vec::new();
        for member in syntax.items.data_members(data.members) {
            let DataMember::Field(field) = member else {
                return None;
            };
            if field.relevance == language_core::BindingRelevance::Erased {
                return None;
            }
            let field_ty = if let Some(math_ty) = field.mathematical_type {
                self.ty(&mut rec_binders, math_ty)?
            } else {
                self.reference_ty(&rec_binders, field.type_reference)?
            };
            let kernel_ctx = self.checked_kernel_context(&rec_binders)?;
            let field_sort = mathematical_kernel::infer_sort(
                &mut self.signature.arena,
                &kernel_ctx,
                field_ty,
                &mut Default::default(),
            )
            .ok()?;
            let field_name = field.name.as_str(syntax);
            let field_sym = context.resolved.parameter_symbol(field.name.source_span());
            rec_binders.push(Binder {
                symbol: field_sym,
                pattern_name: Some(field_name),
                ty: field_ty,
                kind: BinderKind::Parameter,
            });
            fields.push(DependentRecordField {
                name: field_name,
                ty: field_ty,
                sort: field_sort,
                is_requires: false,
            });
        }
        let authored_field_count = fields.len();

        for fact in syntax.items.proof_facts(data.requires_facts) {
            let ProofFact::Expression(expr) = fact else {
                return None;
            };
            let req_ty = self.term(&rec_binders, *expr, None, None).ok()?;
            let kernel_ctx = self.checked_kernel_context(&rec_binders)?;
            let req_sort = mathematical_kernel::infer_sort(
                &mut self.signature.arena,
                &kernel_ctx,
                req_ty,
                &mut Default::default(),
            )
            .ok()?;
            // A record `requires` clause gates a strict proposition; relevant
            // evidence must be stored as an authored field rather than erased.
            if !matches!(req_sort, Sort::Strict(_)) {
                return None;
            }
            rec_binders.push(Binder {
                symbol: None,
                pattern_name: None,
                ty: req_ty,
                kind: BinderKind::Parameter,
            });
            fields.push(DependentRecordField {
                name: "",
                ty: req_ty,
                sort: req_sort,
                is_requires: true,
            });
        }

        let target_level = fields
            .iter()
            .map(|field| field.sort.level())
            .reduce(simplify_max_level)
            .unwrap_or(Level::Constant(0));

        let first = u32::try_from(self.signature.declarations.len()).ok()?;
        let mut ind_ty = self
            .signature
            .arena
            .insert(Term::Sort(Sort::Type(target_level)));
        for &domain in param_types.iter().rev() {
            ind_ty = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: ind_ty,
            });
        }

        let id_levels: Vec<Level> = (0..level_arity).map(Level::Parameter).collect();
        let mut ctor_ty = self.signature.arena.insert(Term::Constant {
            declaration: first,
            levels: id_levels,
        });
        let total_fields = fields.len();
        for p in 0..param_types.len() {
            let var_idx = u32::try_from(total_fields + (param_types.len() - 1 - p)).ok()?;
            let argument = self.signature.arena.insert(Term::Variable(var_idx));
            ctor_ty = self.signature.arena.insert(Term::Apply {
                function: ctor_ty,
                argument,
            });
        }
        for field in fields.iter().rev() {
            ctor_ty = self.signature.arena.insert(Term::Pi {
                domain: field.ty,
                codomain: ctor_ty,
            });
        }
        for &domain in param_types.iter().rev() {
            ctor_ty = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: ctor_ty,
            });
        }

        let declarations = declare_inductive_family(
            &mut self.signature.arena,
            first,
            level_arity,
            num_params,
            ind_ty,
            &[ctor_ty],
        );
        let data_name = data.name.as_str(syntax);
        for (offset, declaration) in declarations.into_iter().enumerate() {
            let (kind, label) = if offset == 0 {
                (
                    SignatureEntryKind::GenericData {
                        declaration: SymbolHandle::from_parts(symbol.raw(), 1),
                    },
                    Box::from(data_name),
                )
            } else if offset == 1 {
                (
                    SignatureEntryKind::Encoding { data: first },
                    format!("{data_name}::new").into_boxed_str(),
                )
            } else {
                (
                    SignatureEntryKind::Encoding { data: first },
                    format!("{data_name} induction").into_boxed_str(),
                )
            };
            self.signature
                .entries
                .push(SignatureEntry { kind, name: label });
            self.signature.declarations.push(declaration);
        }

        // Verify the emitted native inductive block immediately with the kernel.
        mathematical_kernel::check_signature(
            &mut self.signature.arena,
            &self.signature.declarations,
            &mut Default::default(),
        )
        .ok()?;

        let index = self.records.len();
        self.records.push(DependentRecord {
            symbol,
            first,
            level_arity,
            param_layout,
            num_params,
            fields,
            authored_field_count,
        });
        Some(index)
    }

    pub(super) fn instantiate_record_static(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        arguments: &[syntax_trees::expression::StaticMachineArgument],
    ) -> Option<TermHandle> {
        let record_index = self.dependent_record(symbol)?;
        let layout_range = self.records[record_index].param_layout.clone();
        let first = self.records[record_index].first;
        let (levels, argument_terms) = self.instantiate_layout(binders, layout_range, arguments)?;
        let former = self.signature.arena.insert(Term::Constant {
            declaration: first,
            levels,
        });
        Some(
            self.signature
                .arena
                .apply_arguments(former, &argument_terms),
        )
    }

    pub(super) fn instantiate_record_type_references(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        arguments: &[TypeReferenceHandle],
    ) -> Option<TermHandle> {
        let record_index = self.dependent_record(symbol)?;
        let layout_range = self.records[record_index].param_layout.clone();
        let first = self.records[record_index].first;
        let (levels, argument_terms) =
            self.instantiate_layout_type_references(binders, layout_range, arguments)?;
        let former = self.signature.arena.insert(Term::Constant {
            declaration: first,
            levels,
        });
        Some(
            self.signature
                .arena
                .apply_arguments(former, &argument_terms),
        )
    }

    pub(super) fn named_zero_arg_record(&mut self, symbol: SymbolId) -> Option<TermHandle> {
        let record_index = self.dependent_record(symbol)?;
        if self.records[record_index].num_params != 0 || self.records[record_index].level_arity != 0
        {
            return None;
        }
        let first = self.records[record_index].first;
        Some(self.signature.arena.insert(Term::Constant {
            declaration: first,
            levels: Vec::new(),
        }))
    }

    pub(super) fn applied_record(&self, mut ty: TermHandle) -> Option<AppliedRecord> {
        let mut arguments = Vec::new();
        while let Term::Apply { function, argument } = self.signature.arena.get(ty) {
            arguments.push(argument);
            ty = function;
        }
        arguments.reverse();
        let Term::Constant {
            declaration,
            levels,
        } = self.signature.arena.get(ty)
        else {
            return None;
        };
        let (record, info) = self
            .records
            .iter()
            .enumerate()
            .find(|(_, candidate)| candidate.first == declaration)?;
        if levels.len() != info.level_arity as usize || arguments.len() != info.num_params as usize
        {
            return None;
        }
        Some(AppliedRecord {
            record,
            symbol: info.symbol,
            first: declaration,
            levels,
            arguments,
        })
    }

    fn zero_arg_applied_record(&mut self, symbol: SymbolId) -> Option<AppliedRecord> {
        let record = self.dependent_record(symbol)?;
        let info = &self.records[record];
        if info.num_params != 0 || info.level_arity != 0 {
            return None;
        }
        Some(AppliedRecord {
            record,
            symbol,
            first: info.first,
            levels: Vec::new(),
            arguments: Vec::new(),
        })
    }

    pub(super) fn named_record_constructor(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        literal: &TableStructLiteral,
        expected: Option<TermHandle>,
    ) -> Checked<TermHandle> {
        if literal.zero_omitted_fields {
            return Err(Unserved::Expression(
                "zero-initialized omitted fields are not evidence for a mathematical record",
            )
            .at_machine(self.entry));
        }
        let applied = if literal.application_type.is_valid() {
            let explicit_ty = self
                .reference_ty(binders, literal.application_type)
                .ok_or_else(|| {
                    Unserved::Expression("record literal explicit mathematical type")
                        .at_machine(self.entry)
                })?;
            let normalized = self
                .whnf_in_context(binders, explicit_ty)
                .unwrap_or(explicit_ty);
            self.applied_record(normalized).ok_or_else(|| {
                Unserved::Expression("record literal needs a checked mathematical record type")
                    .at_machine(self.entry)
            })?
        } else if let Some(ty) = expected {
            let normalized = self.whnf_in_context(binders, ty).unwrap_or(ty);
            self.applied_record(normalized).ok_or_else(|| {
                Unserved::Expression("record literal needs its expected mathematical record type")
                    .at_machine(self.entry)
            })?
        } else {
            self.zero_arg_applied_record(symbol).ok_or_else(|| {
                Unserved::Expression("record construction needs its expected mathematical type")
                    .at_machine(self.entry)
            })?
        };
        if applied.symbol != symbol {
            return Err(Unserved::Expression(
                "record construction targets a different nominal record",
            )
            .at_machine(self.entry));
        }
        let authored_count = self.records[applied.record].authored_field_count;
        let total_count = self.records[applied.record].fields.len();
        let supplied = self
            .context
            .syntax
            .expressions
            .struct_fields(literal.fields);
        if supplied.len() != authored_count {
            return Err(Unserved::Expression(
                "record construction must supply each declared field",
            )
            .at_machine(self.entry));
        }

        let mut subst: Vec<TermHandle> = applied.arguments.clone();
        let mut field_values: Vec<TermHandle> = Vec::with_capacity(total_count);
        for field_index in 0..authored_count {
            let field_name = self.records[applied.record].fields[field_index].name;
            let field_template = self.records[applied.record].fields[field_index].ty;
            let matching: Vec<_> = supplied
                .iter()
                .filter(|given| {
                    given.qualifier.is_none()
                        && given.name.as_str(self.context.syntax) == field_name
                })
                .collect();
            let [source] = matching.as_slice() else {
                return Err(Unserved::Expression(
                    "record construction needs each declared field once",
                )
                .at_machine(self.entry));
            };
            let expected_field_ty = instantiate_telescope(
                &mut self.signature.arena,
                field_template,
                &applied.levels,
                &subst,
            )
            .ok_or_else(|| {
                Unserved::Expression("record field type instantiation").at_machine(self.entry)
            })?;
            let value = self.term(binders, source.value, Some(expected_field_ty), None)?;
            subst.push(value);
            field_values.push(value);
        }

        for req_index in authored_count..total_count {
            let req_template = self.records[applied.record].fields[req_index].ty;
            let req_ty = instantiate_telescope(
                &mut self.signature.arena,
                req_template,
                &applied.levels,
                &subst,
            )
            .ok_or_else(|| {
                Unserved::Expression("record requirement type instantiation").at_machine(self.entry)
            })?;
            let evidence = self.find_strict_evidence(binders, req_ty).ok_or_else(|| {
                Unserved::Expression(
                    "record construction could not establish required mathematical constraint",
                )
                .at_machine(self.entry)
            })?;
            subst.push(evidence);
            field_values.push(evidence);
        }

        let constructor = self.signature.arena.insert(Term::Constant {
            declaration: applied.first + 1,
            levels: applied.levels,
        });
        let mut args = applied.arguments;
        args.extend(field_values);
        Ok(self.signature.arena.apply_arguments(constructor, &args))
    }

    fn find_strict_evidence(
        &mut self,
        binders: &[Binder<'syntax>],
        expected_prop: TermHandle,
    ) -> Option<TermHandle> {
        let kernel_ctx = self.checked_kernel_context(binders)?;
        let prop_sort = mathematical_kernel::infer_sort(
            &mut self.signature.arena,
            &kernel_ctx,
            expected_prop,
            &mut Default::default(),
        )
        .ok()?;
        let prop_sort_term = self.signature.arena.insert(Term::Sort(prop_sort));

        for (pos, binder) in binders.iter().enumerate().rev() {
            let distance = u32::try_from(binders.len() - 1 - pos).ok()?;
            let binder_ty = shift(&mut self.signature.arena, binder.ty, 0, distance + 1);
            let var = self.signature.arena.insert(Term::Variable(distance));
            if mathematical_kernel::convertible(
                &mut self.signature.arena,
                &kernel_ctx,
                binder_ty,
                expected_prop,
                prop_sort_term,
                &mut Default::default(),
            )
            .ok()
                == Some(true)
            {
                return Some(var);
            }
            let whnf_binder_ty = mathematical_kernel::weak_head_normalize(
                &mut self.signature.arena,
                kernel_ctx.signature(),
                binder_ty,
                &mut Default::default(),
            )
            .unwrap_or(binder_ty);
            if let Term::Box { ty: inner } = self.signature.arena.get(whnf_binder_ty)
                && mathematical_kernel::convertible(
                    &mut self.signature.arena,
                    &kernel_ctx,
                    inner,
                    expected_prop,
                    prop_sort_term,
                    &mut Default::default(),
                )
                .ok()
                    == Some(true)
            {
                return Some(self.open_strict_result(expected_prop, whnf_binder_ty, var));
            }
            if let Some(applied) = self.applied_record(whnf_binder_ty) {
                let authored = self.records[applied.record].authored_field_count;
                let total = self.records[applied.record].fields.len();
                for req_index in authored..total {
                    let Some(projected) = self
                        .project_record_field(binders, &applied, var, req_index)
                        .ok()
                    else {
                        continue;
                    };
                    let Ok(projected_ty) = mathematical_kernel::infer_type(
                        &mut self.signature.arena,
                        &kernel_ctx,
                        projected,
                        &mut Default::default(),
                    ) else {
                        continue;
                    };
                    if mathematical_kernel::convertible(
                        &mut self.signature.arena,
                        &kernel_ctx,
                        projected_ty,
                        expected_prop,
                        prop_sort_term,
                        &mut Default::default(),
                    )
                    .ok()
                        == Some(true)
                    {
                        return Some(projected);
                    }
                }
            }
        }
        None
    }

    pub(super) fn named_record_projection(
        &mut self,
        binders: &[Binder<'syntax>],
        member: &syntax_trees::expression::TableMemberExpression,
    ) -> Checked<TermHandle> {
        let receiver = self.term(binders, member.receiver, None, None)?;
        let kernel_ctx = self.checked_kernel_context(binders).ok_or_else(|| {
            Unserved::Expression("record projection needs a checked kernel context")
                .at_machine(self.entry)
        })?;
        let mut budget = Default::default();
        let inferred_ty = mathematical_kernel::infer_type(
            &mut self.signature.arena,
            &kernel_ctx,
            receiver,
            &mut budget,
        )
        .map_err(|_| {
            Unserved::Expression("record projection needs a checked receiver type")
                .at_machine(self.entry)
        })?;
        let receiver_ty = mathematical_kernel::weak_head_normalize(
            &mut self.signature.arena,
            kernel_ctx.signature(),
            inferred_ty,
            &mut budget,
        )
        .unwrap_or(inferred_ty);
        let applied = self.applied_record(receiver_ty).ok_or_else(|| {
            Unserved::Expression("field selection requires a checked mathematical record")
                .at_machine(self.entry)
        })?;
        let member_name = member.member.as_str(self.context.syntax);
        let authored = self.records[applied.record].authored_field_count;
        let field_index = match member.position {
            Some(pos) => ((pos as usize) < authored).then_some(pos as usize),
            None => self.records[applied.record].fields[..authored]
                .iter()
                .position(|field| !field.is_requires && field.name == member_name),
        }
        .ok_or_else(|| {
            Unserved::Expression("record has no such mathematical field").at_machine(self.entry)
        })?;
        self.project_record_field(binders, &applied, receiver, field_index)
    }

    pub(super) fn project_static_evidence_argument(
        &mut self,
        binders: &[Binder<'syntax>],
        argument: &syntax_trees::expression::StaticMachineArgument,
        projection: &syntax_trees::expression::EvidenceProjection,
    ) -> Option<TermHandle> {
        let term_name = projection.term.as_str(self.context.syntax);
        let receiver = self
            .context
            .resolved
            .static_argument_symbol(self.context.dense_index, argument)
            .and_then(|sym| self.variable_with_name(binders, sym, Some(term_name)))
            .or_else(|| {
                let distance = binders.iter().rev().position(|binder| {
                    matches!(
                        binder.kind,
                        BinderKind::Parameter | BinderKind::Field { .. }
                    ) && binder.pattern_name == Some(term_name)
                })?;
                Some(
                    self.signature
                        .arena
                        .insert(Term::Variable(u32::try_from(distance).ok()?)),
                )
            })?;
        let kernel_ctx = self.checked_kernel_context(binders)?;
        let mut budget = Default::default();
        let inferred_ty = mathematical_kernel::infer_type(
            &mut self.signature.arena,
            &kernel_ctx,
            receiver,
            &mut budget,
        )
        .ok()?;
        let receiver_ty = mathematical_kernel::weak_head_normalize(
            &mut self.signature.arena,
            kernel_ctx.signature(),
            inferred_ty,
            &mut budget,
        )
        .unwrap_or(inferred_ty);
        let applied = self.applied_record(receiver_ty)?;
        let member_name = projection.member.as_str(self.context.syntax);
        let authored = self.records[applied.record].authored_field_count;
        let field_index = self.records[applied.record].fields[..authored]
            .iter()
            .position(|field| !field.is_requires && field.name == member_name)?;
        self.project_record_field(binders, &applied, receiver, field_index)
            .ok()
    }

    fn build_record_projection_step(
        &mut self,
        binders: &[Binder<'syntax>],
        applied: &AppliedRecord,
        subject_ty: TermHandle,
        subject: TermHandle,
        target_field: usize,
        s_projs: &[TermHandle],
    ) -> Option<TermHandle> {
        let total_fields = self.records[applied.record].fields.len();
        let target_template = self.records[applied.record].fields[target_field].ty;

        let shifted_args: Vec<TermHandle> = applied
            .arguments
            .iter()
            .map(|&arg| shift(&mut self.signature.arena, arg, 0, 1))
            .collect();
        let mut motive_subst = Vec::with_capacity(shifted_args.len() + target_field);
        motive_subst.extend_from_slice(&shifted_args);
        motive_subst.extend_from_slice(&s_projs[..target_field]);
        let motive_body_raw = instantiate_telescope(
            &mut self.signature.arena,
            target_template,
            &applied.levels,
            &motive_subst,
        )?;

        let mut motive_binders = binders.to_vec();
        motive_binders.push(Binder {
            symbol: None,
            pattern_name: None,
            ty: subject_ty,
            kind: BinderKind::Parameter,
        });
        let motive_ctx = self.checked_kernel_context(&motive_binders)?;
        let motive_sort = mathematical_kernel::infer_sort(
            &mut self.signature.arena,
            &motive_ctx,
            motive_body_raw,
            &mut Default::default(),
        )
        .ok()?;
        let is_strict = matches!(motive_sort, Sort::Strict(_));
        let motive_level = motive_sort.level();

        let motive_body = if is_strict {
            self.signature.arena.insert(Term::Box {
                ty: motive_body_raw,
            })
        } else {
            motive_body_raw
        };
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: subject_ty,
            body: motive_body,
        });

        let mut minor_domains = Vec::with_capacity(total_fields);
        for m in 0..total_fields {
            let field_template = self.records[applied.record].fields[m].ty;
            let shift_amount = u32::try_from(m).ok()?;
            let mut domain_subst = Vec::with_capacity(applied.arguments.len() + m);
            for &arg in &applied.arguments {
                let shifted_arg = if shift_amount == 0 {
                    arg
                } else {
                    shift(&mut self.signature.arena, arg, 0, shift_amount)
                };
                domain_subst.push(shifted_arg);
            }
            for prev in 0..m {
                let var = self
                    .signature
                    .arena
                    .insert(Term::Variable(u32::try_from(m - 1 - prev).ok()?));
                domain_subst.push(var);
            }
            let domain_m = instantiate_telescope(
                &mut self.signature.arena,
                field_template,
                &applied.levels,
                &domain_subst,
            )?;
            minor_domains.push(domain_m);
        }

        let field_var = self.signature.arena.insert(Term::Variable(
            u32::try_from(total_fields - 1 - target_field).ok()?,
        ));
        let mut minor = if is_strict {
            let field_ty_at_end = shift(
                &mut self.signature.arena,
                minor_domains[target_field],
                0,
                u32::try_from(total_fields - target_field).ok()?,
            );
            self.signature.arena.insert(Term::BoxIntro {
                ty: field_ty_at_end,
                value: field_var,
            })
        } else {
            field_var
        };
        for &domain in minor_domains.iter().rev() {
            minor = self.signature.arena.insert(Term::Lambda {
                domain,
                body: minor,
            });
        }

        let mut rec_levels = applied.levels.clone();
        rec_levels.push(motive_level);
        let recursor = self.signature.arena.insert(Term::Constant {
            declaration: applied.first + 2,
            levels: rec_levels,
        });
        let mut rec_args = applied.arguments.clone();
        rec_args.push(motive);
        rec_args.push(minor);
        rec_args.push(subject);
        let rec_app = self.signature.arena.apply_arguments(recursor, &rec_args);

        if is_strict {
            let result_ty = substitute(&mut self.signature.arena, motive_body_raw, subject);
            let boxed_ty = self.signature.arena.insert(Term::Box { ty: result_ty });
            Some(self.open_strict_result(result_ty, boxed_ty, rec_app))
        } else {
            Some(rec_app)
        }
    }

    pub(super) fn project_record_field(
        &mut self,
        binders: &[Binder<'syntax>],
        applied: &AppliedRecord,
        subject: TermHandle,
        target_field: usize,
    ) -> Checked<TermHandle> {
        let former = self.signature.arena.insert(Term::Constant {
            declaration: applied.first,
            levels: applied.levels.clone(),
        });
        let subject_ty = self
            .signature
            .arena
            .apply_arguments(former, &applied.arguments);

        // Build `s.f_0, ..., s.f_{target_field - 1}` in `[binders..., s: subject_ty]`
        // iteratively so `target_field`'s dependent motive refers to earlier projections.
        let mut s_projs: Vec<TermHandle> = Vec::with_capacity(target_field);
        if target_field > 0 {
            let mut s_binders = binders.to_vec();
            s_binders.push(Binder {
                symbol: None,
                pattern_name: None,
                ty: subject_ty,
                kind: BinderKind::Parameter,
            });
            let shifted_args: Vec<TermHandle> = applied
                .arguments
                .iter()
                .map(|&arg| shift(&mut self.signature.arena, arg, 0, 1))
                .collect();
            let shifted_applied = AppliedRecord {
                record: applied.record,
                symbol: applied.symbol,
                first: applied.first,
                levels: applied.levels.clone(),
                arguments: shifted_args,
            };
            let s_former = self.signature.arena.insert(Term::Constant {
                declaration: shifted_applied.first,
                levels: shifted_applied.levels.clone(),
            });
            let s_subject_ty = self
                .signature
                .arena
                .apply_arguments(s_former, &shifted_applied.arguments);
            let s_var = self.signature.arena.insert(Term::Variable(0));
            for prev in 0..target_field {
                let shifted_s_projs: Vec<TermHandle> = s_projs
                    .iter()
                    .map(|&proj| shift(&mut self.signature.arena, proj, 1, 1))
                    .collect();
                let proj = self
                    .build_record_projection_step(
                        &s_binders,
                        &shifted_applied,
                        s_subject_ty,
                        s_var,
                        prev,
                        &shifted_s_projs,
                    )
                    .ok_or_else(|| {
                        Unserved::Expression("dependent record field projection")
                            .at_machine(self.entry)
                    })?;
                s_projs.push(proj);
            }
        }

        self.build_record_projection_step(
            binders,
            applied,
            subject_ty,
            subject,
            target_field,
            &s_projs,
        )
        .ok_or_else(|| {
            Unserved::Expression("dependent record field projection").at_machine(self.entry)
        })
    }
}
