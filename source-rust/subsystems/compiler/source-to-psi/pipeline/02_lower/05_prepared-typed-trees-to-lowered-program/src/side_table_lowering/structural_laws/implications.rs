// Named implications are transparent definitions. Preserve the written result
// separately from the body so Stage 06 must check the latter against the former.
use super::*;
use mathematical_kernel::{GenericPlainData, GenericPlainField};
use symbol_resolved_trees::side_table::{IntrinsicDeclaration, SymbolId};
use syntax_trees::item::{
    MathematicalDefinitionBody, MathematicalParameterHandle, MathematicalTypeHandle,
    MathematicalTypeNode,
};
use syntax_trees::types::TypeReferenceNode;
use terminal_check_tables::mathematics::{ArgumentBinder, ArgumentSite};
mod inductives;
mod parameters;
use inductives::GenericFamily;
use parameters::{Definition, Parameter};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum BinderKind<'syntax> {
    Parameter,
    Field {
        capture: arena::Handle<syntax_trees::expression::MatchSubjectCapture>,
        pattern_head: ExpressionHandle,
        field_index: u32,
        field_name: &'syntax str,
    },
    RecursiveResult {
        definition: SymbolId,
        subject: usize,
        field: usize,
        parameters: usize,
        strict: bool,
    },
}

#[derive(Clone)]
pub(super) struct Binder<'syntax> {
    pub(super) symbol: Option<SymbolId>,
    pub(super) pattern_name: Option<&'syntax str>,
    pub(super) ty: TermHandle,
    pub(super) kind: BinderKind<'syntax>,
}

pub(in crate::side_table_lowering) fn append(
    context: &SideTableContext<'_>,
    signature: &mut MathematicalSignature,
    entry: MachineId,
    collect_mathematics: bool,
) -> Checked<()> {
    let syntax = context.syntax;
    // Only earlier kernel declarations become available for applications.
    // Keep parser order for emission and a sorted index for symbol lookups.
    let mut definitions: Vec<_> = context
        .resolved
        .mathematical_definitions
        .iter()
        .map(|&(symbol, _)| (symbol, None))
        .collect();
    definitions.sort_unstable_by_key(|row| row.0);
    let mut layouts = Vec::new();
    let mut levels = Vec::new();
    let mut sort_binders = Vec::new();
    let mut generics: Vec<GenericFamily<'_>> = Vec::new();
    for &(symbol, handle) in &context.resolved.mathematical_definitions {
        let definition = syntax.root_mathematical_definition(handle);
        let parameters = syntax.items.mathematical_parameters(definition.parameters);
        // A proposition can itself be a generic parameter. Its witnesses
        // then have a named domain, not a literal Strict domain.
        let generics_params = syntax.items.type_parameters(definition.type_parameters);
        if !parameters::has_sort_parameter(context, generics_params)
            && !parameters.iter().any(|&parameter| {
                let domain = syntax.items.mathematical_parameter(parameter).ty;
                matches!(syntax.items.mathematical_type(domain),
                    MathematicalTypeNode::Ordinary(reference)
                        if context.resolved.is_strict_type(context.dense_index, *reference))
            })
        {
            continue;
        }
        let (body, inner) = match definition.body {
            MathematicalDefinitionBody::Definition(body) => (body, &[][..]),
            MathematicalDefinitionBody::DependentArrow { binders, body } => {
                (body, syntax.items.mathematical_parameters(binders))
            }
            MathematicalDefinitionBody::Assumption => continue,
        };
        if !collect_mathematics {
            return Err(
                Unserved::Type("a named implication requires the mathematical signature")
                    .at_machine(entry),
            );
        }
        let mut binders = Vec::with_capacity(parameters.len() + inner.len());
        levels.clear();
        sort_binders.clear();
        let sites_start = signature.argument_sources.sites.len();
        let mut reader = Reader {
            entry,
            current_definition: symbol,
            current_layout: 0..0,
            context,
            definitions: &definitions,
            levels: &mut levels,
            sort_binders: &mut sort_binders,
            layouts: &mut layouts,
            generics: &mut generics,
            signature,
            scope: None,
        };
        let mut domains = Vec::new();
        let layout = reader
            .parameters(&mut binders, &mut domains, generics_params)
            .ok_or_else(|| {
                Unserved::Type("named implication static parameters").at_machine(entry)
            })?;
        reader.current_layout = layout.clone();
        let level_arity = u32::try_from(reader.levels.len())
            .map_err(|_| Unserved::Type("named implication level arity").at_machine(entry))?;
        domains.extend(reader.domains(&mut binders, parameters).ok_or_else(|| {
            Unserved::Type("named implication parameter domain").at_machine(entry)
        })?);
        let mut result = reader
            .ty(&mut binders, definition.result)
            .ok_or_else(|| Unserved::Type("named implication result").at_machine(entry))?;
        let inner_domains = reader
            .domains(&mut binders, inner)
            .ok_or_else(|| Unserved::Type("named implication arrow domain").at_machine(entry))?;
        let recursive_definition = inner.is_empty().then_some(symbol);
        let expected_body = inner.is_empty().then_some(result);
        let mut proof = reader.term(&binders, body, expected_body, recursive_definition)?;
        for domain in inner_domains.into_iter().rev() {
            proof = signature.arena.insert(Term::Pi {
                domain,
                codomain: proof,
            });
        }
        for domain in domains.into_iter().rev() {
            result = signature.arena.insert(Term::Pi {
                domain,
                codomain: result,
            });
            proof = signature.arena.insert(Term::Lambda {
                domain,
                body: proof,
            });
        }
        let declaration_position = signature.declarations.len();
        for site in &mut signature.argument_sources.sites[sites_start..] {
            site.declaration = declaration_position;
        }
        let index = u32::try_from(declaration_position)
            .map_err(|_| Unserved::Type("named implication declaration index").at_machine(entry))?;
        let position = definitions
            .binary_search_by_key(&symbol, |row| row.0)
            .map_err(|_| Unserved::Type("named implication symbol").at_machine(entry))?;
        definitions[position].1 = Some(Definition { index, layout });
        signature
            .declarations
            .push(Declaration::definition(level_arity, result, proof));
        signature.entries.push(SignatureEntry {
            name: definition.name.as_str(syntax).into(),
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(symbol.raw(), 1),
                cases: None,
            },
        });
    }
    Ok(())
}

struct Reader<'scope, 'syntax> {
    entry: MachineId,
    current_definition: SymbolId,
    current_layout: std::ops::Range<usize>,
    definitions: &'scope [(SymbolId, Option<Definition>)],
    layouts: &'scope mut Vec<Parameter>,
    levels: &'scope mut Vec<SymbolId>,
    sort_binders: &'scope mut Vec<(SymbolId, Level)>,
    generics: &'scope mut Vec<GenericFamily<'syntax>>,
    context: &'scope SideTableContext<'syntax>,
    signature: &'scope mut MathematicalSignature,
    scope: Option<usize>,
}

impl<'syntax> Reader<'_, 'syntax> {
    pub(super) fn bind_name(&mut self, domain: TermHandle, name: Option<&str>) {
        let parent = self.scope;
        self.scope = Some(self.signature.argument_sources.binders.len());
        self.signature
            .argument_sources
            .binders
            .push(ArgumentBinder {
                domain,
                parent,
                name: name.map(Into::into),
            });
    }

    fn apply(
        &mut self,
        binders: &[Binder<'syntax>],
        mut function: TermHandle,
        inputs: &[ExpressionHandle],
    ) -> Checked<TermHandle> {
        for (index, &input) in inputs.iter().enumerate() {
            let argument = self.term(binders, input, None, None)?;
            function = self
                .signature
                .arena
                .insert(Term::Apply { function, argument });
            self.signature.argument_sources.sites.push(ArgumentSite {
                declaration: 0,
                application: function,
                position: index + 1,
                span: self.context.syntax.expressions.source_span(input),
                scope: self.scope,
            });
        }
        Ok(function)
    }

    fn kernel_context(&self, binders: &[Binder<'syntax>]) -> Option<mathematical_kernel::Context> {
        let level_arity = u32::try_from(self.levels.len()).ok()?;
        let signature =
            mathematical_kernel::Signature::from_declarations(self.signature.declarations.clone());
        let mut context =
            mathematical_kernel::Context::with_level_arity(level_arity).with_signature(signature);
        for binder in binders {
            context = context.extend(binder.ty);
        }
        Some(context)
    }

    fn domains(
        &mut self,
        binders: &mut Vec<Binder<'syntax>>,
        parameters: &[MathematicalParameterHandle],
    ) -> Option<Vec<TermHandle>> {
        let mut domains = Vec::with_capacity(parameters.len());
        for &handle in parameters {
            let parameter = self.context.syntax.items.mathematical_parameter(handle);
            let domain = self.ty(binders, parameter.ty)?;
            let binder = self
                .context
                .resolved
                .parameter_symbol(parameter.name.source_span())?;
            binders.push(Binder {
                symbol: Some(binder),
                pattern_name: None,
                ty: domain,
                kind: BinderKind::Parameter,
            });
            self.bind_name(domain, Some(parameter.name.as_str(self.context.syntax)));
            domains.push(domain);
        }
        Some(domains)
    }

    fn variable_with_name(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        name: Option<&str>,
    ) -> Option<TermHandle> {
        if let Some(distance) = binders.iter().rev().position(|binder| {
            binder.kind == BinderKind::Parameter && binder.symbol == Some(symbol)
        }) {
            return Some(
                self.signature
                    .arena
                    .insert(Term::Variable(u32::try_from(distance).ok()?)),
            );
        }
        if let Some(spelling) = name
            && let Some(distance) = binders.iter().rev().position(|binder| {
                matches!(
                    binder.kind,
                    BinderKind::Parameter | BinderKind::Field { .. }
                ) && binder.pattern_name == Some(spelling)
            })
        {
            return Some(
                self.signature
                    .arena
                    .insert(Term::Variable(u32::try_from(distance).ok()?)),
            );
        }
        self.instantiate(binders, symbol, &[])
    }

    fn variable(&mut self, binders: &[Binder<'syntax>], symbol: SymbolId) -> Option<TermHandle> {
        self.variable_with_name(binders, symbol, None)
    }

    fn level(&self, reference: TypeReferenceHandle) -> Option<Level> {
        let syntax = self.context.syntax;
        let references = &syntax.type_references;
        let argument = match references.type_reference(reference) {
            TypeReferenceNode::Generic {
                arguments,
                lifetime_arguments,
                ..
            } if lifetime_arguments.is_empty() => {
                let [argument] = references.type_reference_handles(*arguments) else {
                    return None;
                };
                *argument
            }
            TypeReferenceNode::StaticSelection(selection) => {
                let application = selection.application.as_ref()?;
                if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
                    return None;
                }
                let [argument] = application.arguments.as_ref() else {
                    return None;
                };
                return self.static_level(argument);
            }
            _ => return None,
        };
        if !argument.is_valid() {
            return None;
        }
        self.reference_level(argument)
    }

    pub(super) fn sort(
        &self,
        reference: TypeReferenceHandle,
        intrinsic: IntrinsicDeclaration,
    ) -> Option<Sort> {
        match intrinsic {
            IntrinsicDeclaration::Strict => Some(Sort::Strict(self.level(reference)?)),
            IntrinsicDeclaration::TypeWitness => Some(Sort::Type(self.level(reference)?)),
            _ => None,
        }
    }

    pub(super) fn reference_ty(
        &mut self,
        binders: &[Binder<'syntax>],
        reference: TypeReferenceHandle,
    ) -> Option<TermHandle> {
        let context = self.context;
        let syntax = context.syntax;
        let symbol = context
            .resolved
            .type_symbol(context.dense_index, reference)?;
        match context.resolved.intrinsic(symbol.raw()) {
            Some(intrinsic) => {
                let sort = self.sort(reference, intrinsic)?;
                Some(self.signature.arena.insert(Term::Sort(sort)))
            }
            None => match syntax.type_references.type_reference(reference) {
                TypeReferenceNode::Named(identifier) => {
                    if identifier.as_str(syntax) == "bool" {
                        return Some(self.signature.arena.insert(Term::Two));
                    }
                    self.variable(binders, symbol)
                }
                TypeReferenceNode::Generic {
                    arguments,
                    lifetime_arguments,
                    ..
                } if lifetime_arguments.is_empty() => {
                    let arg_handles = syntax.type_references.type_reference_handles(*arguments);
                    let mut lowered_args = Vec::with_capacity(arg_handles.len());
                    for &arg_ref in arg_handles {
                        lowered_args.push(self.reference_ty(binders, arg_ref)?);
                    }
                    self.named_data_type(binders, symbol, &lowered_args)
                }
                _ => None,
            },
        }
    }

    fn ty(
        &mut self,
        binders: &mut Vec<Binder<'syntax>>,
        handle: MathematicalTypeHandle,
    ) -> Option<TermHandle> {
        let context = self.context;
        let syntax = context.syntax;
        match syntax.items.mathematical_type(handle) {
            MathematicalTypeNode::Ordinary(reference) => self.reference_ty(binders, *reference),
            MathematicalTypeNode::Arrow {
                binder,
                domain,
                codomain,
            } => {
                let domain = self.ty(binders, *domain)?;
                // An unnamed arrow still shifts every outer variable by one.
                let symbol = match binder {
                    Some(name) => Some(context.resolved.parameter_symbol(name.source_span())?),
                    None => None,
                };
                binders.push(Binder {
                    symbol,
                    pattern_name: None,
                    ty: domain,
                    kind: BinderKind::Parameter,
                });
                let parent = self.scope;
                self.bind_name(domain, binder.as_ref().map(|name| name.as_str(syntax)));
                let codomain = self.ty(binders, *codomain)?;
                self.scope = parent;
                binders.pop();
                Some(self.signature.arena.insert(Term::Pi { domain, codomain }))
            }
            MathematicalTypeNode::Application { callee, arguments } => {
                let function = self.ty(binders, *callee)?;
                self.apply(
                    binders,
                    function,
                    syntax.expressions.expression_handles(*arguments),
                )
                .ok()
            }
        }
    }

    fn term(
        &mut self,
        binders: &[Binder<'syntax>],
        handle: ExpressionHandle,
        expected: Option<TermHandle>,
        recursive_definition: Option<SymbolId>,
    ) -> Checked<TermHandle> {
        let context = self.context;
        let expressions = &context.syntax.expressions;
        match expressions.expression(handle) {
            ExpressionNode::Match(matched) => {
                self.named_match(binders, *matched, expected, recursive_definition)
            }
            ExpressionNode::StructLiteral(literal) => self.named_constructor(
                binders,
                handle,
                expressions.struct_literal(*literal),
                expected,
            ),
            ExpressionNode::Member(member_handle) => {
                let member = expressions.member(*member_handle);
                if let ExpressionNode::SavedSubject(saved) = expressions.expression(member.receiver)
                {
                    let member_name = member.member.as_str(context.syntax);
                    if let Some(distance) = binders.iter().rev().position(|binder| {
                        matches!(
                            binder.kind,
                            BinderKind::Field {
                                capture,
                                pattern_head,
                                field_index,
                                field_name,
                            } if capture == saved.capture
                                && pattern_head == saved.pattern_head
                                && match member.position {
                                    Some(pos) => field_index == pos,
                                    None => field_name == member_name,
                                }
                        )
                    }) {
                        return Ok(self.signature.arena.insert(Term::Variable(
                            u32::try_from(distance).map_err(|_| {
                                Unserved::Expression("field binder distance").at_machine(self.entry)
                            })?,
                        )));
                    }
                }
                Err(Unserved::Expression(
                    "field is not bound by the current mathematical match arm",
                )
                .at_machine(self.entry))
            }
            ExpressionNode::Boolean(value) => {
                Ok(self
                    .signature
                    .arena
                    .insert(if *value { Term::TwoOne } else { Term::TwoZero }))
            }
            ExpressionNode::Name {
                members,
                application,
            } => {
                let symbol = context
                    .resolved
                    .expression_symbol(context.dense_index, handle)
                    .ok_or_else(|| {
                        Unserved::Expression("named implication proof term").at_machine(self.entry)
                    })?;
                if application.is_none()
                    && let Some((owner, ordinal)) = context.resolved.variant_owner(symbol)
                {
                    return self.named_unit_constructor(expected, owner, ordinal as usize);
                }
                let path = expressions.identifier_path_members(*members);
                if path.len() != 1 {
                    return Err(
                        Unserved::Expression("named implication proof term").at_machine(self.entry)
                    );
                }
                let spelling = path[0].as_str(context.syntax);
                match application {
                    None => self
                        .variable_with_name(binders, symbol, Some(spelling))
                        .ok_or_else(|| {
                            Unserved::Expression("named implication proof term")
                                .at_machine(self.entry)
                        }),
                    Some(app) if app.lifetime_arguments.is_empty() && !app.member.is_valid() => {
                        self.instantiate(binders, symbol, &app.arguments)
                            .ok_or_else(|| {
                                Unserved::Expression("named implication proof term")
                                    .at_machine(self.entry)
                            })
                    }
                    _ => {
                        Err(Unserved::Expression("named implication proof term")
                            .at_machine(self.entry))
                    }
                }
            }
            ExpressionNode::Call(_) => {
                let call = expressions.call(handle);
                // The parser marks even a single unqualified name as static.
                // Reject receivers, then resolve names through the binder table.
                if !call.callee.is_valid()
                    || call.receiver.is_valid()
                    || call.is_runtime_invoke
                    || !call.lifetime_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                    || call
                        .operational_acknowledgement
                        .has_waiting_acknowledgement()
                {
                    return Err(
                        Unserved::Expression("named implication proof term").at_machine(self.entry)
                    );
                }
                let direct_callee = match expressions.expression(call.callee) {
                    ExpressionNode::Name {
                        members,
                        application: None,
                    } if expressions.identifier_path_members(*members).len() == 1 => context
                        .resolved
                        .expression_symbol(context.dense_index, call.callee),
                    _ => None,
                };
                if let Some(callee_symbol) = direct_callee {
                    if context.resolved.intrinsic(callee_symbol.raw())
                        == Some(IntrinsicDeclaration::Identity)
                    {
                        let [type_argument] = call.machine_arguments.as_ref() else {
                            return Err(Unserved::Expression("identity needs its carrier type")
                                .at_machine(self.entry));
                        };
                        let [left_expr, right_expr] =
                            expressions.expression_handles(call.arguments)
                        else {
                            return Err(Unserved::Expression("identity needs both endpoints")
                                .at_machine(self.entry));
                        };
                        let carrier = self
                            .static_carrier_type(binders, type_argument)
                            .ok_or_else(|| {
                                Unserved::Expression("identity needs its carrier type")
                                    .at_machine(self.entry)
                            })?;
                        let left = self.term(binders, *left_expr, Some(carrier), None)?;
                        let right = self.term(binders, *right_expr, Some(carrier), None)?;
                        return Ok(self.signature.arena.insert(Term::Id {
                            ty: carrier,
                            left,
                            right,
                        }));
                    }
                    if callee_symbol == self.current_definition {
                        return self.named_recursive_call(binders, call);
                    }
                }
                let function = if call.machine_arguments.is_empty() {
                    self.term(binders, call.callee, None, None)?
                } else {
                    let symbol = direct_callee.ok_or_else(|| {
                        Unserved::Expression("named implication proof term").at_machine(self.entry)
                    })?;
                    self.instantiate(binders, symbol, &call.machine_arguments)
                        .ok_or_else(|| {
                            Unserved::Expression("named implication proof term")
                                .at_machine(self.entry)
                        })?
                };
                self.apply(
                    binders,
                    function,
                    expressions.expression_handles(call.arguments),
                )
            }
            _ => Err(Unserved::Expression("named implication proof term").at_machine(self.entry)),
        }
    }
}
