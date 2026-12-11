//! Applications of record and inductive types in mathematical definitions.
//! Open type arguments remain terms in the definition's own telescope.

use super::named_definitions::{NamedBinder, NamedBinding};
use super::*;
use crate::source_state::data::{DataMember, DataProperties, DataVariant, TypeParameterKind};
use crate::source_state::expression::{
    BinaryOperator, CompletedValueCapture, ExpressionHandle, ExpressionNode, MatchFieldAction,
    MatchPattern, TableDestructurePattern, TableMatchExpression, TableStructLiteral,
};
use crate::source_state::types::TypeReferenceHandle;

pub(super) struct AppliedSum {
    pub(super) shape: usize,
    pub(super) source: SymbolHandle,
    pub(super) first: u32,
    pub(super) arguments: Vec<TermHandle>,
    pub(super) levels: Vec<Level>,
}

impl Converter<'_, '_> {
    pub(super) fn named_data_type(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        levels: &[SymbolHandle],
        symbol: SymbolHandle,
        references: &[TypeReferenceHandle],
    ) -> Checked<TermHandle> {
        let typed = self.program.typed;
        let data = typed
            .unique_data_definition_by_symbol(symbol)
            .ok_or_else(|| {
                reject_signature(
                    id,
                    "mathematical type application needs its data declaration",
                )
            })?;
        // Constrained constructors and indexed families have additional obligations.
        let parameters = typed.data_type_parameters(data);
        if data.supply_mode != language_core::DataSupplyMode::CheckedShape
            || data.predicate_subject_type.is_valid()
            || data.zero_gated
            || data.generic_instance.is_some()
            || !data.requires_facts.is_empty()
            || data.quotient.is_some()
            || data.cleanup_selection.is_some()
            || !data.conformance_bounds.is_empty()
            || !data.lifetime_parameters.is_empty()
            || !data.package_parameters.is_empty()
            || parameters.len() != references.len()
            || parameters.len() != data.type_parameters.len()
            || parameters
                .iter()
                .any(|param| param.kind != TypeParameterKind::Type)
        {
            return Err(reject_signature(
                id,
                "mathematical type application needs the full unconstrained sum or record",
            ));
        }
        let mut arguments = Vec::with_capacity(references.len());
        for (parameter, &reference) in parameters.iter().zip(references) {
            self.named_argument_bounds(id, parameter, reference)?;
            arguments.push(self.named_reference(id, scope, levels, reference)?);
        }
        let members = typed.data_members(data);
        if !members.is_empty() && members.iter().all(|m| matches!(m, DataMember::Field(_))) {
            let entry = self.named_record(id, data)?;
            let former = self.constant(entry);
            return Ok(self.signature.arena.apply_arguments(former, &arguments));
        }
        if data.properties != DataProperties::default()
            || !parameters
                .iter()
                .all(|param| param.bounds == DataProperties::default())
            || !members.iter().all(|member| {
                matches!(member, DataMember::Variant(case) if case.requires_facts.is_empty())
            })
        {
            return Err(reject_signature(
                id,
                "mathematical type application needs the full unconstrained sum",
            ));
        }
        let (parameters, fields) = self
            .program
            .generic_template_fields(symbol)
            .map_err(|why| reject_signature(id, why))?;
        let cases = fields
            .into_iter()
            .map(|fields| {
                fields
                    .into_iter()
                    .map(|field| match field {
                        TemplateField::Recursive => Ok(GenericPlainField::Recursive),
                        TemplateField::Parameter(position) => {
                            Ok(GenericPlainField::Parameter(position))
                        }
                        TemplateField::Closed => Err(reject_signature(
                            id,
                            "closed field needs its mathematical type",
                        )),
                    })
                    .collect::<Checked<Vec<_>>>()
            })
            .collect::<Checked<Vec<_>>>()?;
        let (first, _) = self.generic_block(id, symbol, parameters, cases)?;
        let domains = scope.iter().map(|binder| binder.ty).collect::<Vec<_>>();
        let level_arity = index(id, levels.len())?;
        let levels = arguments
            .iter()
            .map(|&ty| self.domain_level(id, level_arity, &domains, ty))
            .collect::<Checked<Vec<_>>>()?;
        let former = self.signature.arena.insert(Term::Constant {
            declaration: first,
            levels,
        });
        Ok(self.signature.arena.apply_arguments(former, &arguments))
    }

    /// Keep the record's nominal head for field selection. Its definition
    /// reduces to the same tuple as a concrete record at those arguments.
    fn named_record(
        &mut self,
        id: MachineId,
        data: &crate::source_state::data::DataDefinition,
    ) -> Checked<u32> {
        if let Some((_, entry)) = self
            .named_records
            .iter()
            .find(|(symbol, _)| *symbol == data.symbol)
        {
            return entry.ok_or_else(|| {
                reject_signature(id, "record depends on its own unfinished mathematical type")
            });
        }
        let position = self.named_records.len();
        self.named_records.push((data.symbol, None));
        let typed = self.program.typed;
        let (_, scope) = self.named_binders(id, typed.data_type_parameters(data).iter())?;
        let domains: Vec<_> = scope.iter().map(|binder| binder.ty).collect();
        let members = typed.data_members(data);
        let mut fields = Vec::with_capacity(members.len());
        let mut level = Level::Constant(0);
        for member in members {
            let DataMember::Field(field) = member else {
                return Err(foreign_signature(
                    id,
                    "mathematical record needs its exact fields",
                ));
            };
            if field.mathematical_type.is_some() || field.relevance.is_erased() {
                return Err(reject_signature(
                    id,
                    "generic record needs its dependent mathematical field",
                ));
            }
            let ty = self.named_reference(id, &scope, &[], field.type_reference)?;
            level = level.maximum(self.domain_level(id, 0, &domains, ty)?);
            fields.push(ty);
        }
        let mut body =
            self.signature.arena.product_type(&fields).ok_or_else(|| {
                reject_signature(id, "mathematical record needs at least one field")
            })?;
        let mut ty = self.signature.arena.insert(Term::Sort(Sort::Type(level)));
        for domain in domains.into_iter().rev() {
            ty = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: ty,
            });
            body = self.signature.arena.insert(Term::Lambda { domain, body });
        }
        let entry = self.push(
            Declaration::definition(0, ty, body),
            SignatureEntryKind::GenericData {
                declaration: data.symbol,
            },
            self.name(data.symbol),
        );
        self.named_records[position].1 = Some(entry);
        Ok(entry)
    }

    /// Recover the exact nominal family and its type arguments. A constructor
    /// of another sum has no introduction rule at this expected type.
    pub(super) fn applied_sum(&self, id: MachineId, mut ty: TermHandle) -> Checked<AppliedSum> {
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
            return Err(reject_signature(
                id,
                "sum needs its expected inductive type",
            ));
        };
        let Some((shape, (source, _, generic))) = self
            .generic
            .iter()
            .enumerate()
            .find(|(_, (_, first, _))| *first == declaration)
        else {
            return Err(reject_signature(
                id,
                "sum needs its declared generic inductive family",
            ));
        };
        if levels.len() != arguments.len() || arguments.len() != generic.parameters() as usize {
            return Err(reject_signature(id, "sum has another parameter telescope"));
        }
        Ok(AppliedSum {
            shape,
            source: *source,
            first: declaration,
            arguments,
            levels,
        })
    }
}

impl Converter<'_, '_> {
    fn named_case_index(
        &self,
        id: MachineId,
        sum: &AppliedSum,
        symbol: SymbolHandle,
    ) -> Checked<(usize, &DataVariant)> {
        let typed = self.program.typed;
        let data = typed
            .unique_data_definition_by_symbol(sum.source)
            .ok_or_else(|| foreign_signature(id, "case has no declaring inductive family"))?;
        typed
            .data_members(data)
            .iter()
            .enumerate()
            .find_map(|(position, member)| {
                let DataMember::Variant(case) = member else {
                    return None;
                };
                (case.symbol == symbol).then_some((position, case))
            })
            .ok_or_else(|| reject_signature(id, "case belongs to a different inductive family"))
    }

    /// Instantiate each constructor argument at the actual element types.
    /// The inductive declaration supplies the parameter correspondence.
    pub(super) fn named_payload_types(
        &mut self,
        id: MachineId,
        sum: &AppliedSum,
        ty: TermHandle,
        case: usize,
    ) -> Checked<Vec<TermHandle>> {
        let fields = self.generic[sum.shape]
            .2
            .fields(case)
            .ok_or_else(|| foreign_signature(id, "sum has no such constructor"))?;
        Ok(fields
            .iter()
            .map(|kind| match *kind {
                GenericPlainField::Recursive => ty,
                GenericPlainField::Parameter(at) => sum.arguments[at as usize],
                GenericPlainField::Closed(ty) => ty,
            })
            .collect())
    }

    pub(super) fn named_constructor(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        levels: &[SymbolHandle],
        literal: &TableStructLiteral,
        expected: Option<TermHandle>,
    ) -> Checked<TermHandle> {
        let ty = expected.ok_or_else(|| {
            reject_signature(id, "constructor needs its expected mathematical type")
        })?;
        let sum = self.applied_sum(id, ty)?;
        let symbol = literal
            .case_symbol
            .ok_or_else(|| reject_signature(id, "a sum value needs a case"))?;
        let (at, declaration) = self.named_case_index(id, &sum, symbol)?;
        if literal.type_symbol != sum.source
            || literal.package.is_some()
            || literal.zero_omitted_fields
            || literal.application_type.is_valid()
        {
            return Err(reject_signature(
                id,
                "case construction has explicit indices, hidden fields or defaults",
            ));
        }
        let typed = self.program.typed;
        let payload_fields = typed.data_payload_fields(declaration);
        let supplied = typed.expression_table.struct_fields(literal.fields);
        if supplied.len() != payload_fields.len() {
            return Err(reject_signature(
                id,
                "case construction must supply each payload field",
            ));
        }
        let domains = self.named_payload_types(id, &sum, ty, at)?;
        let mut arguments = sum.arguments;
        arguments.reserve(payload_fields.len());
        for (field, domain) in payload_fields.iter().zip(domains) {
            let source = supplied
                .iter()
                .find(|given| given.field_symbol == field.symbol)
                .ok_or_else(|| {
                    reject_signature(id, "constructor needs its declared payload fields")
                })?;
            arguments.push(self.named_term(id, scope, levels, source.value, Some(domain))?);
        }
        let constructor = self.signature.arena.insert(Term::Constant {
            declaration: sum.first + 1 + at as u32,
            levels: sum.levels,
        });
        Ok(self
            .signature
            .arena
            .apply_arguments(constructor, &arguments))
    }

    /// Typing includes the case test in the arm condition. The inductive
    /// eliminator implements that test, and cannot skip a field test or guard.
    fn unconditional_case(
        &self,
        capture: arena::Handle<CompletedValueCapture>,
        pattern: &TableDestructurePattern,
    ) -> bool {
        let table = &self.program.typed.expression_table;
        if pattern.application_type.is_valid()
            || pattern.guard.is_valid()
            || !pattern.proof_selectors.is_empty()
            || !table.expression_is_valid(pattern.condition)
        {
            return false;
        }
        matches!(table.expression(pattern.condition), ExpressionNode::Binary(b)
            if b.operator == BinaryOperator::And && !b.negation
            && matches!(table.expression(b.right), ExpressionNode::Boolean(true))
            && matches!(table.expression(b.left), ExpressionNode::Binary(tag)
                if tag.operator == BinaryOperator::CaseMembership && !tag.negation && tag.right == pattern.head
                && matches!(table.expression(tag.left), ExpressionNode::SavedSubject(saved)
                    if saved.capture == capture && saved.pattern_head == pattern.head
                    && self.program.typed.saved_value_source(saved) == Some(table.value_capture(capture).subject))))
    }

    pub(super) fn named_match(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        levels: &[SymbolHandle],
        (expression, matched): (ExpressionHandle, TableMatchExpression),
        expected: Option<TermHandle>,
        definition: Option<SymbolHandle>,
    ) -> Checked<TermHandle> {
        let result = expected
            .ok_or_else(|| reject_signature(id, "mathematical match needs its result type"))?;
        let typed = self.program.typed;
        let table = &typed.expression_table;
        let &[capture] = table.match_captures(matched) else {
            return Err(reject_signature(
                id,
                "mathematical match needs one inductive subject",
            ));
        };
        if !table.contains_value_capture(capture)
            || table.value_capture(capture).owner
                != crate::source_state::expression::ValueCaptureOwner::Match
            || table.value_capture(capture).definition != expression
        {
            return Err(foreign_signature(
                id,
                "match without its exact completed subject capture",
            ));
        }
        let subject = self.named_term(
            id,
            scope,
            levels,
            table.value_capture(capture).subject,
            None,
        )?;
        let context = self.term_context(
            index(id, levels.len())?,
            scope.iter().map(|binder| binder.ty),
        );
        let ty = mathematical_kernel::infer_type(
            &mut self.signature.arena,
            &context,
            subject,
            &mut Default::default(),
        )
        .map_err(|_| reject_signature(id, "mathematical match needs the type of its subject"))?;
        let result_sort = mathematical_kernel::infer_sort(
            &mut self.signature.arena,
            &context,
            result,
            &mut Default::default(),
        )
        .map_err(|_| reject_signature(id, "mathematical match needs a well-formed result type"))?;
        // Data recursors return Type. Box a strict result at its own level
        // while computing the branches, then open the result for the caller.
        let strict = matches!(result_sort, Sort::Strict(_));
        let motive_result = if strict {
            self.signature.arena.insert(Term::Box { ty: result })
        } else {
            result
        };
        let sum = self.applied_sum(id, ty)?;
        let count = self.generic[sum.shape].2.cases();
        let mut branches = vec![None; count];
        for arm in table.match_arms(matched.arms) {
            let &[pattern] = table.match_patterns(arm.patterns) else {
                return Err(reject_signature(
                    id,
                    "mathematical match needs one constructor pattern per arm",
                ));
            };
            if arm.guard.is_valid() {
                return Err(reject_signature(
                    id,
                    "mathematical match needs unguarded constructor arms",
                ));
            }
            let (pattern_head, listed, has_rest) = match pattern {
                MatchPattern::Value(head) => (head, &[][..], false),
                MatchPattern::Destructure(pattern)
                    if self.unconditional_case(capture, &pattern)
                        && table.match_fields(pattern.fields).iter().all(|f| {
                            matches!(
                                f.action,
                                MatchFieldAction::Bind(_) | MatchFieldAction::Waive
                            )
                        }) =>
                {
                    (
                        pattern.head,
                        table.match_fields(pattern.fields),
                        pattern.has_rest,
                    )
                }
                _ => {
                    return Err(reject_signature(
                        id,
                        "mathematical match needs unguarded constructor arms",
                    ));
                }
            };
            let case_symbol = self
                .program
                .named_case(pattern_head)
                .ok_or_else(|| reject_signature(id, "match pattern has no declared constructor"))?;
            let (at, declaration) = self.named_case_index(id, &sum, case_symbol)?;
            if branches[at].is_some() {
                return Err(reject_signature(
                    id,
                    "mathematical match repeats a constructor arm",
                ));
            }
            let payload_fields = typed.data_payload_fields(declaration);
            if listed.iter().any(|given| {
                given.component != language_core::PatternComponent::Fields
                    || !payload_fields
                        .iter()
                        .any(|field| field.symbol == given.field_symbol)
            }) {
                return Err(reject_signature(
                    id,
                    "match binds a field outside the constructor payload",
                ));
            }
            let domains = self.named_payload_types(id, &sum, ty, at)?;
            let mut under_case = Vec::with_capacity(scope.len() + payload_fields.len());
            under_case.extend_from_slice(scope);
            for (i, (field, domain)) in payload_fields.iter().zip(domains).enumerate() {
                let mut selected = listed
                    .iter()
                    .filter(|given| given.field_symbol == field.symbol);
                let bound = match (selected.next().map(|given| &given.action), selected.next()) {
                    (Some(MatchFieldAction::Bind(_)), None) => true,
                    (Some(MatchFieldAction::Waive), None) => false,
                    (None, None) if has_rest => false,
                    _ => {
                        return Err(reject_signature(
                            id,
                            "mathematical match needs each payload field once",
                        ));
                    }
                };
                let field_of = bound.then_some((capture, pattern_head));
                let ty = shift(&mut self.signature.arena, domain, 0, index(id, i)?);
                under_case.push(NamedBinder {
                    symbol: if field_of.is_some() {
                        field.symbol
                    } else {
                        SymbolHandle::default()
                    },
                    ty,
                    binding: field_of.map_or(NamedBinding::Parameter, |(capture, pattern)| {
                        NamedBinding::Field(capture, pattern)
                    }),
                });
            }
            // Every recursive field contributes a result, including when the
            // arm ignores it. Only an outer match on a definition parameter
            // computes the definition itself at the smaller field.
            let recursive = self.generic[sum.shape]
                .2
                .fields(at)
                .into_iter()
                .flatten()
                .enumerate()
                .filter_map(|(field, kind)| {
                    (*kind == GenericPlainField::Recursive).then_some(field)
                });
            for field in recursive {
                let binding = match (definition, self.signature.arena.get(subject)) {
                    (Some(definition), Term::Variable(i)) => NamedBinding::RecursiveResult {
                        definition,
                        subject: scope.len() - 1 - i as usize,
                        field: scope.len() + field,
                        parameters: scope.len(),
                        strict,
                    },
                    _ => NamedBinding::Parameter,
                };
                let ty = shift(
                    &mut self.signature.arena,
                    motive_result,
                    0,
                    index(id, under_case.len() - scope.len())?,
                );
                under_case.push(NamedBinder {
                    symbol: SymbolHandle::default(),
                    ty,
                    binding,
                });
            }
            let added = &under_case[scope.len()..];
            let arm_type = shift(
                &mut self.signature.arena,
                result,
                0,
                index(id, added.len())?,
            );
            let mut body = self.named_term(id, &under_case, levels, arm.value, Some(arm_type))?;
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
            branches[at] = Some(body);
        }
        let motive_body = shift(&mut self.signature.arena, motive_result, 0, 1);
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: ty,
            body: motive_body,
        });
        let mut arguments = sum.arguments;
        arguments.reserve(branches.len() + 2);
        arguments.push(motive);
        for branch in branches {
            arguments.push(branch.ok_or_else(|| {
                reject_signature(id, "mathematical match omits a constructor arm")
            })?);
        }
        arguments.push(subject);
        let mut eliminator_levels = sum.levels;
        eliminator_levels.push(result_sort.level());
        let eliminator = self.signature.arena.insert(Term::Constant {
            declaration: sum.first + 1 + count as u32,
            levels: eliminator_levels,
        });
        let application = self.signature.arena.apply_arguments(eliminator, &arguments);
        Ok(if strict {
            self.open_strict_result(result, motive_result, application)
        } else {
            application
        })
    }
}
