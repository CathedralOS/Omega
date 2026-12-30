// Generic inductive family declaration, constructor terms, structural matches,
// and checked structural recursion for named mathematical definitions.
use super::*;
use syntax_trees::expression::{
    MatchFieldAction, MatchPattern, TableCallExpression, TableMatchExpression, TableStructLiteral,
};
use syntax_trees::item::{DataMember, DataProperties, TypeParameterKind};

pub(super) struct GenericFamily<'syntax> {
    pub(super) symbol: SymbolId,
    pub(super) first: u32,
    pub(super) shape: GenericPlainData,
    pub(super) case_fields: Vec<Vec<&'syntax str>>,
}

struct AppliedSum {
    family: usize,
    symbol: SymbolId,
    first: u32,
    arguments: Vec<TermHandle>,
    levels: Vec<Level>,
}

impl<'syntax> Reader<'_, 'syntax> {
    fn generic_family(&mut self, symbol: SymbolId) -> Option<usize> {
        if let Some(existing) = self
            .generics
            .iter()
            .position(|family| family.symbol == symbol)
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
            || !data.requires_facts.is_empty()
            || data.quotient.is_some()
            || data.access_policy.is_some()
            || !data.lifetime_parameters.is_empty()
            || data.properties != DataProperties::default()
        {
            return None;
        }
        let type_parameters = syntax.items.type_parameters(data.type_parameters);
        if type_parameters.is_empty()
            || !type_parameters.iter().all(|param| {
                matches!(param.kind, TypeParameterKind::Type)
                    && param.bounds == DataProperties::default()
            })
        {
            return None;
        }
        let param_symbols: Vec<Option<SymbolId>> = type_parameters
            .iter()
            .map(|param| context.resolved.parameter_symbol(param.name.source_span()))
            .collect();
        let param_names: Vec<&str> = type_parameters
            .iter()
            .map(|param| param.name.as_str(syntax))
            .collect();
        let match_type_param = |type_ref: TypeReferenceHandle| -> Option<u32> {
            let TypeReferenceNode::Named(ident) = syntax.type_references.type_reference(type_ref)
            else {
                return None;
            };
            let resolved_sym = context.resolved.type_symbol(context.dense_index, type_ref);
            let spelling = ident.as_str(syntax);
            let position = param_symbols.iter().zip(param_names.iter()).position(
                |(&param_sym, &param_name)| {
                    (param_sym.is_some() && param_sym == resolved_sym) || param_name == spelling
                },
            )?;
            u32::try_from(position).ok()
        };

        let mut case_names = Vec::new();
        let mut case_fields = Vec::new();
        let mut case_kinds = Vec::new();
        for member in syntax.items.data_members(data.members) {
            let DataMember::Variant(variant) = member else {
                return None;
            };
            if !variant.requires_facts.is_empty() {
                return None;
            }
            let payload = syntax.items.data_payload_fields(variant.payload);
            let mut field_names = Vec::with_capacity(payload.len());
            let mut field_kinds = Vec::with_capacity(payload.len());
            for field in payload {
                let kind = match syntax.type_references.type_reference(field.type_reference) {
                    TypeReferenceNode::Named(_) => {
                        GenericPlainField::Parameter(match_type_param(field.type_reference)?)
                    }
                    TypeReferenceNode::Generic {
                        arguments,
                        lifetime_arguments,
                        ..
                    } if lifetime_arguments.is_empty() => {
                        let base = context
                            .resolved
                            .type_symbol(context.dense_index, field.type_reference)?;
                        if base != symbol {
                            return None;
                        }
                        let arg_handles = syntax.type_references.type_reference_handles(*arguments);
                        if arg_handles.len() != type_parameters.len() {
                            return None;
                        }
                        for (expected_pos, &arg_ref) in arg_handles.iter().enumerate() {
                            if match_type_param(arg_ref)? != expected_pos as u32 {
                                return None;
                            }
                        }
                        GenericPlainField::Recursive
                    }
                    _ => return None,
                };
                field_names.push(field.name.as_str(syntax));
                field_kinds.push(kind);
            }
            case_names.push(variant.name.as_str(syntax));
            case_fields.push(field_names);
            case_kinds.push(field_kinds);
        }
        let parameter_count = u32::try_from(type_parameters.len()).ok()?;
        let shape = GenericPlainData::new(parameter_count, case_kinds)?;
        let first = u32::try_from(self.signature.declarations.len()).ok()?;
        let declarations = shape.declarations(&mut self.signature.arena, first);
        let data_name = data.name.as_str(syntax);
        for (offset, declaration) in declarations.into_iter().enumerate() {
            let (kind, label) = if offset == 0 {
                (
                    SignatureEntryKind::GenericData {
                        declaration: SymbolHandle::from_parts(symbol.raw(), 1),
                    },
                    Box::from(data_name),
                )
            } else if offset <= case_names.len() {
                (
                    SignatureEntryKind::Encoding { data: first },
                    format!("{data_name}::{}", case_names[offset - 1]).into_boxed_str(),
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
        let index = self.generics.len();
        self.generics.push(GenericFamily {
            symbol,
            first,
            shape,
            case_fields,
        });
        Some(index)
    }

    pub(super) fn named_data_type(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        arguments: &[TermHandle],
    ) -> Option<TermHandle> {
        let family_index = self.generic_family(symbol)?;
        if self.generics[family_index].shape.parameters() as usize != arguments.len() {
            return None;
        }
        let kernel_context = self.kernel_context(binders)?;
        let mut levels = Vec::with_capacity(arguments.len());
        for &arg_ty in arguments {
            let Sort::Type(level) = mathematical_kernel::infer_sort(
                &mut self.signature.arena,
                &kernel_context,
                arg_ty,
                &mut Default::default(),
            )
            .ok()?
            else {
                return None;
            };
            levels.push(level);
        }
        let first = self.generics[family_index].first;
        let former = self.signature.arena.insert(Term::Constant {
            declaration: first,
            levels,
        });
        Some(self.signature.arena.apply_arguments(former, arguments))
    }

    fn applied_sum(&self, mut ty: TermHandle) -> Option<AppliedSum> {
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
        let (family, info) = self
            .generics
            .iter()
            .enumerate()
            .find(|(_, generic)| generic.first == declaration)?;
        if levels.len() != arguments.len() || arguments.len() != info.shape.parameters() as usize {
            return None;
        }
        Some(AppliedSum {
            family,
            symbol: info.symbol,
            first: declaration,
            arguments,
            levels,
        })
    }

    fn payload_types(
        &self,
        sum: &AppliedSum,
        subject_ty: TermHandle,
        case: usize,
    ) -> Option<Vec<TermHandle>> {
        let fields = self.generics[sum.family].shape.fields(case)?;
        Some(
            fields
                .iter()
                .map(|kind| match *kind {
                    GenericPlainField::Recursive => subject_ty,
                    GenericPlainField::Parameter(at) => sum.arguments[at as usize],
                    GenericPlainField::Closed(ty) => ty,
                })
                .collect(),
        )
    }

    pub(super) fn named_unit_constructor(
        &mut self,
        expected: Option<TermHandle>,
        owner: SymbolId,
        case: usize,
    ) -> Checked<TermHandle> {
        let ty = expected.ok_or_else(|| {
            Unserved::Expression("constructor needs its expected mathematical type")
                .at_machine(self.entry)
        })?;
        let sum = self.applied_sum(ty).ok_or_else(|| {
            Unserved::Expression("sum needs its declared generic inductive family")
                .at_machine(self.entry)
        })?;
        if owner != sum.symbol {
            return Err(
                Unserved::Expression("case belongs to a different inductive family")
                    .at_machine(self.entry),
            );
        }
        let field_count = self.generics[sum.family]
            .shape
            .fields(case)
            .map(<[GenericPlainField]>::len)
            .ok_or_else(|| {
                Unserved::Expression("sum has no such constructor").at_machine(self.entry)
            })?;
        if field_count != 0 {
            return Err(
                Unserved::Expression("case construction must supply each payload field")
                    .at_machine(self.entry),
            );
        }
        let constructor = self.signature.arena.insert(Term::Constant {
            declaration: sum.first + 1 + case as u32,
            levels: sum.levels,
        });
        Ok(self
            .signature
            .arena
            .apply_arguments(constructor, &sum.arguments))
    }

    pub(super) fn named_constructor(
        &mut self,
        binders: &[Binder<'syntax>],
        handle: ExpressionHandle,
        literal: &TableStructLiteral,
        expected: Option<TermHandle>,
    ) -> Checked<TermHandle> {
        let ty = expected.ok_or_else(|| {
            Unserved::Expression("constructor needs its expected mathematical type")
                .at_machine(self.entry)
        })?;
        let sum = self.applied_sum(ty).ok_or_else(|| {
            Unserved::Expression("sum needs its declared generic inductive family")
                .at_machine(self.entry)
        })?;
        let symbol = self
            .context
            .resolved
            .expression_symbol(self.context.dense_index, handle)
            .ok_or_else(|| {
                Unserved::Expression("a sum value needs a case").at_machine(self.entry)
            })?;
        let (owner, ordinal) = self.context.resolved.variant_owner(symbol).ok_or_else(|| {
            Unserved::Expression("a sum value needs a case").at_machine(self.entry)
        })?;
        if owner != sum.symbol || literal.zero_omitted_fields || literal.application_type.is_valid()
        {
            return Err(Unserved::Expression(
                "case construction has mismatched family, explicit indices, or defaults",
            )
            .at_machine(self.entry));
        }
        let case = ordinal as usize;
        let declared_fields = self.generics[sum.family]
            .case_fields
            .get(case)
            .cloned()
            .ok_or_else(|| {
                Unserved::Expression("sum has no such constructor").at_machine(self.entry)
            })?;
        let supplied = self
            .context
            .syntax
            .expressions
            .struct_fields(literal.fields);
        if supplied.len() != declared_fields.len() {
            return Err(
                Unserved::Expression("case construction must supply each payload field")
                    .at_machine(self.entry),
            );
        }
        let domains = self.payload_types(&sum, ty, case).ok_or_else(|| {
            Unserved::Expression("sum has no such constructor").at_machine(self.entry)
        })?;
        let mut arguments = sum.arguments;
        for (field_name, domain) in declared_fields.into_iter().zip(domains) {
            let source = supplied
                .iter()
                .find(|given| {
                    given.qualifier.is_none()
                        && given.name.as_str(self.context.syntax) == field_name
                })
                .ok_or_else(|| {
                    Unserved::Expression("constructor needs its declared payload fields")
                        .at_machine(self.entry)
                })?;
            arguments.push(self.term(binders, source.value, Some(domain), None)?);
        }
        let constructor = self.signature.arena.insert(Term::Constant {
            declaration: sum.first + 1 + case as u32,
            levels: sum.levels,
        });
        Ok(self
            .signature
            .arena
            .apply_arguments(constructor, &arguments))
    }

    fn open_strict_result(
        &mut self,
        ty: TermHandle,
        boxed: TermHandle,
        scrutinee: TermHandle,
    ) -> TermHandle {
        let motive_body = shift(&mut self.signature.arena, ty, 0, 1);
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: boxed,
            body: motive_body,
        });
        let value = self.signature.arena.insert(Term::Variable(0));
        let body = self.signature.arena.insert(Term::Lambda {
            domain: ty,
            body: value,
        });
        self.signature.arena.insert(Term::BoxElim {
            motive,
            body,
            scrutinee,
        })
    }

    pub(super) fn named_match(
        &mut self,
        binders: &[Binder<'syntax>],
        matched: TableMatchExpression,
        expected: Option<TermHandle>,
        recursive_definition: Option<SymbolId>,
    ) -> Checked<TermHandle> {
        let result = expected.ok_or_else(|| {
            Unserved::Expression("mathematical match needs its result type").at_machine(self.entry)
        })?;
        let syntax = self.context.syntax;
        let expressions = &syntax.expressions;
        let [subject_capture] = expressions.match_captures(matched) else {
            return Err(
                Unserved::Expression("mathematical match needs one inductive subject")
                    .at_machine(self.entry),
            );
        };
        let subject_expr = expressions.match_subject(*subject_capture).subject;
        let subject = self.term(binders, subject_expr, None, None)?;
        let kernel_context = self.kernel_context(binders).ok_or_else(|| {
            Unserved::Expression("mathematical match context").at_machine(self.entry)
        })?;
        let subject_ty = mathematical_kernel::infer_type(
            &mut self.signature.arena,
            &kernel_context,
            subject,
            &mut Default::default(),
        )
        .map_err(|_| {
            Unserved::Expression("mathematical match needs the type of its subject")
                .at_machine(self.entry)
        })?;
        let result_sort = mathematical_kernel::infer_sort(
            &mut self.signature.arena,
            &kernel_context,
            result,
            &mut Default::default(),
        )
        .map_err(|_| {
            Unserved::Expression("mathematical match needs a well-formed result type")
                .at_machine(self.entry)
        })?;
        // Data recursors return Type. Box a strict result at its own level
        // while computing the branches, then open the result for the caller.
        let strict = matches!(result_sort, Sort::Strict(_));
        let motive_result = if strict {
            self.signature.arena.insert(Term::Box { ty: result })
        } else {
            result
        };
        let sum = self.applied_sum(subject_ty).ok_or_else(|| {
            Unserved::Expression("sum needs its declared generic inductive family")
                .at_machine(self.entry)
        })?;
        let case_count = self.generics[sum.family].shape.cases();
        let mut branches = vec![None; case_count];
        for arm in expressions.match_arms(matched.arms) {
            let [pattern] = expressions.match_patterns(arm.patterns) else {
                return Err(Unserved::Expression(
                    "mathematical match needs one constructor pattern per arm",
                )
                .at_machine(self.entry));
            };
            if arm.guard.is_valid() {
                return Err(Unserved::Expression(
                    "mathematical match needs unguarded constructor arms",
                )
                .at_machine(self.entry));
            }
            let (pattern_head, listed, has_rest) = match pattern {
                MatchPattern::Value(head) => (*head, &[][..], false),
                MatchPattern::Destructure(destructure)
                    if !destructure.application_type.is_valid()
                        && !destructure.guard.is_valid()
                        && !destructure.subject_binding.is_valid()
                        && expressions
                            .match_fields(destructure.fields)
                            .iter()
                            .all(|field| {
                                matches!(
                                    field.action,
                                    MatchFieldAction::Bind(_) | MatchFieldAction::Waive
                                )
                            }) =>
                {
                    (
                        destructure.head,
                        expressions.match_fields(destructure.fields),
                        destructure.has_rest,
                    )
                }
                _ => {
                    return Err(Unserved::Expression(
                        "mathematical match needs unguarded constructor arms",
                    )
                    .at_machine(self.entry));
                }
            };
            let case_symbol = self
                .context
                .resolved
                .expression_symbol(self.context.dense_index, pattern_head)
                .ok_or_else(|| {
                    Unserved::Expression("match pattern has no declared constructor")
                        .at_machine(self.entry)
                })?;
            let (owner, ordinal) = self
                .context
                .resolved
                .variant_owner(case_symbol)
                .ok_or_else(|| {
                    Unserved::Expression("match pattern has no declared constructor")
                        .at_machine(self.entry)
                })?;
            if owner != sum.symbol {
                return Err(
                    Unserved::Expression("case belongs to a different inductive family")
                        .at_machine(self.entry),
                );
            }
            let case = ordinal as usize;
            if case >= case_count {
                return Err(
                    Unserved::Expression("sum has no such constructor").at_machine(self.entry)
                );
            }
            if branches[case].is_some() {
                return Err(
                    Unserved::Expression("mathematical match repeats a constructor arm")
                        .at_machine(self.entry),
                );
            }
            let declared_fields = self.generics[sum.family].case_fields[case].clone();
            if listed.iter().enumerate().any(|(pos, given)| {
                let member_name = given.member.as_str(syntax);
                if member_name.is_empty() {
                    pos >= declared_fields.len()
                } else {
                    !declared_fields.contains(&member_name)
                }
            }) {
                return Err(Unserved::Expression(
                    "match binds a field outside the constructor payload",
                )
                .at_machine(self.entry));
            }
            let domains = self.payload_types(&sum, subject_ty, case).ok_or_else(|| {
                Unserved::Expression("sum has no such constructor").at_machine(self.entry)
            })?;
            let saved_scope = self.scope;
            let mut under_case = binders.to_vec();
            for (field_index, (field_name, domain)) in
                declared_fields.iter().zip(domains).enumerate()
            {
                let mut selected = listed.iter().enumerate().filter(|(pos, given)| {
                    let member_name = given.member.as_str(syntax);
                    if member_name.is_empty() {
                        *pos == field_index
                    } else {
                        member_name == *field_name
                    }
                });
                let pattern_name = match (selected.next().map(|(_, g)| &g.action), selected.next())
                {
                    (Some(MatchFieldAction::Bind(ident)), None) => {
                        let text = ident.as_str(syntax);
                        (text != "_").then_some(text)
                    }
                    (Some(MatchFieldAction::Waive), None) => None,
                    (None, None) if has_rest => None,
                    _ => {
                        self.scope = saved_scope;
                        return Err(Unserved::Expression(
                            "mathematical match needs each payload field once",
                        )
                        .at_machine(self.entry));
                    }
                };
                let shifted_domain = shift(
                    &mut self.signature.arena,
                    domain,
                    0,
                    u32::try_from(field_index).map_err(|_| {
                        Unserved::Expression("mathematical match field index")
                            .at_machine(self.entry)
                    })?,
                );
                let kind = if pattern_name.is_some() {
                    BinderKind::Field {
                        capture: *subject_capture,
                        pattern_head,
                        field_index: u32::try_from(field_index).map_err(|_| {
                            Unserved::Expression("mathematical match field index")
                                .at_machine(self.entry)
                        })?,
                        field_name,
                    }
                } else {
                    BinderKind::Parameter
                };
                under_case.push(Binder {
                    symbol: None,
                    pattern_name,
                    ty: shifted_domain,
                    kind,
                });
                self.bind_name(shifted_domain, pattern_name);
            }
            let recursive_fields: Vec<usize> = self.generics[sum.family]
                .shape
                .fields(case)
                .into_iter()
                .flatten()
                .enumerate()
                .filter_map(|(field_index, kind)| {
                    (*kind == GenericPlainField::Recursive).then_some(field_index)
                })
                .collect();
            for field_index in recursive_fields {
                let kind = match (recursive_definition, self.signature.arena.get(subject)) {
                    (Some(definition), Term::Variable(subject_debruijn)) => {
                        BinderKind::RecursiveResult {
                            definition,
                            subject: binders.len() - 1 - subject_debruijn as usize,
                            field: binders.len() + field_index,
                            parameters: binders.len(),
                            strict,
                        }
                    }
                    _ => BinderKind::Parameter,
                };
                let shift_amount =
                    u32::try_from(under_case.len() - binders.len()).map_err(|_| {
                        Unserved::Expression("mathematical match hypothesis shift")
                            .at_machine(self.entry)
                    })?;
                let ih_ty = shift(&mut self.signature.arena, motive_result, 0, shift_amount);
                under_case.push(Binder {
                    symbol: None,
                    pattern_name: None,
                    ty: ih_ty,
                    kind,
                });
                self.bind_name(ih_ty, None);
            }
            let added = &under_case[binders.len()..];
            let added_count = u32::try_from(added.len()).map_err(|_| {
                Unserved::Expression("mathematical match binder count").at_machine(self.entry)
            })?;
            let arm_type = shift(&mut self.signature.arena, result, 0, added_count);
            let body_result = self.term(&under_case, arm.value, Some(arm_type), None);
            self.scope = saved_scope;
            let mut body = body_result?;
            if strict {
                body = self.signature.arena.insert(Term::BoxIntro {
                    ty: arm_type,
                    value: body,
                });
            }
            for binder in added.iter().rev() {
                body = self.signature.arena.insert(Term::Lambda {
                    domain: binder.ty,
                    body,
                });
            }
            branches[case] = Some(body);
        }
        let motive_body = shift(&mut self.signature.arena, motive_result, 0, 1);
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: subject_ty,
            body: motive_body,
        });
        let mut arguments = sum.arguments;
        arguments.push(motive);
        for branch in branches {
            arguments.push(branch.ok_or_else(|| {
                Unserved::Expression("mathematical match omits a constructor arm")
                    .at_machine(self.entry)
            })?);
        }
        arguments.push(subject);
        let mut eliminator_levels = sum.levels;
        eliminator_levels.push(result_sort.level());
        let eliminator = self.signature.arena.insert(Term::Constant {
            declaration: sum.first + 1 + case_count as u32,
            levels: eliminator_levels,
        });
        let application = self.signature.arena.apply_arguments(eliminator, &arguments);
        Ok(if strict {
            self.open_strict_result(result, motive_result, application)
        } else {
            application
        })
    }

    pub(super) fn named_recursive_call(
        &mut self,
        binders: &[Binder<'syntax>],
        call: &TableCallExpression,
    ) -> Checked<TermHandle> {
        let layout_range = self.current_layout.clone();
        let (universes, mut arguments) = self
            .instantiate_layout(binders, layout_range, &call.machine_arguments)
            .ok_or_else(|| {
                Unserved::Expression("recursive mathematical call needs its static arguments")
                    .at_machine(self.entry)
            })?;
        if universes.len() != self.levels.len()
            || !universes
                .iter()
                .enumerate()
                .all(|(i, level)| *level == Level::Parameter(i as u32))
        {
            return Err(
                Unserved::Expression("recursive mathematical call changes its universes")
                    .at_machine(self.entry),
            );
        }
        for &arg in self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
        {
            arguments.push(self.term(binders, arg, None, None)?);
        }
        for (distance, binder) in binders.iter().rev().enumerate() {
            let BinderKind::RecursiveResult {
                definition,
                subject,
                field,
                parameters,
                strict,
            } = binder.kind
            else {
                continue;
            };
            if definition == self.current_definition
                && arguments.len() == parameters
                && arguments.iter().enumerate().all(|(i, argument)| {
                    let expected_pos = if i == subject { field } else { i };
                    matches!(
                        self.signature.arena.get(*argument),
                        Term::Variable(v) if v as usize == binders.len() - 1 - expected_pos
                    )
                })
            {
                let value =
                    self.signature
                        .arena
                        .insert(Term::Variable(u32::try_from(distance).map_err(|_| {
                            Unserved::Expression("recursive mathematical call distance")
                                .at_machine(self.entry)
                        })?));
                if strict {
                    let boxed = shift(
                        &mut self.signature.arena,
                        binder.ty,
                        0,
                        u32::try_from(distance + 1).map_err(|_| {
                            Unserved::Expression("recursive mathematical call shift")
                                .at_machine(self.entry)
                        })?,
                    );
                    let Term::Box { ty } = self.signature.arena.get(boxed) else {
                        return Err(Unserved::Expression(
                            "strict recursive result needs a boxed hypothesis",
                        )
                        .at_machine(self.entry));
                    };
                    return Ok(self.open_strict_result(ty, boxed, value));
                }
                return Ok(value);
            }
        }
        Err(Unserved::Expression(
            "recursive mathematical call must use a recursive field and its original parameters",
        )
        .at_machine(self.entry))
    }
}
