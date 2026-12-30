// Named implications are transparent definitions. Preserve the written result
// separately from the body so Stage 06 must check the latter against the former.
use super::*;
use symbol_resolved_trees::side_table::{IntrinsicDeclaration, SymbolId};
use syntax_trees::item::{
    MathematicalDefinitionBody, MathematicalParameterHandle, MathematicalTypeHandle,
    MathematicalTypeNode,
};
use syntax_trees::types::TypeReferenceNode;
use terminal_check_tables::mathematics::{ArgumentBinder, ArgumentSite, ArgumentSources};
mod parameters;
use parameters::{Definition, Parameter};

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
    let mut carriers = Vec::new();
    for &(symbol, handle) in &context.resolved.mathematical_definitions {
        let definition = syntax.root_mathematical_definition(handle);
        let parameters = syntax.items.mathematical_parameters(definition.parameters);
        // Include helpers over generic carriers, even when their propositions
        // occur only under arrows or they only compose functions.
        let generics = syntax.items.type_parameters(definition.type_parameters);
        if !parameters::has_carrier(context, generics)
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
        carriers.clear();
        let mut reader = Reader {
            context,
            definitions: &definitions,
            levels: &mut levels,
            carriers: &mut carriers,
            layouts: &mut layouts,
            arena: &mut signature.arena,
            declaration: signature.declarations.len(),
            sources: &mut signature.argument_sources,
            scope: None,
        };
        let mut domains = Vec::new();
        let layout = reader
            .parameters(&mut binders, &mut domains, generics)
            .ok_or_else(|| {
                Unserved::Type("named implication static parameters").at_machine(entry)
            })?;
        for (parameter, slot) in generics.iter().zip(layout.clone()) {
            if matches!(reader.layouts[slot], Parameter::Carrier(_)) {
                reader.bind_name(Some(parameter.name.as_str(syntax)));
            }
        }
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
        let mut proof = reader.term(&binders, body).ok_or_else(|| {
            Unserved::Expression("named implication proof term").at_machine(entry)
        })?;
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
        let index = u32::try_from(signature.declarations.len())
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
    definitions: &'scope [(SymbolId, Option<Definition>)],
    layouts: &'scope mut Vec<Parameter>,
    levels: &'scope mut Vec<SymbolId>,
    carriers: &'scope mut Vec<(SymbolId, Level)>,
    context: &'scope SideTableContext<'syntax>,
    arena: &'scope mut mathematical_kernel::TermArena,
    declaration: usize,
    sources: &'scope mut ArgumentSources,
    scope: Option<usize>,
}

impl Reader<'_, '_> {
    fn bind_name(&mut self, name: Option<&str>) {
        let parent = self.scope;
        self.scope = Some(self.sources.binders.len());
        self.sources.binders.push(ArgumentBinder {
            parent,
            name: name.map(Into::into),
        });
    }

    fn apply(
        &mut self,
        binders: &[Option<SymbolId>],
        mut function: TermHandle,
        inputs: &[ExpressionHandle],
    ) -> Option<TermHandle> {
        for (index, &input) in inputs.iter().enumerate() {
            let argument = self.term(binders, input)?;
            function = self.arena.insert(Term::Apply { function, argument });
            self.sources.sites.push(ArgumentSite {
                declaration: self.declaration,
                application: function,
                position: index + 1,
                span: self.context.syntax.expressions.source_span(input),
                scope: self.scope,
            });
        }
        Some(function)
    }

    fn domains(
        &mut self,
        binders: &mut Vec<Option<SymbolId>>,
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
            binders.push(Some(binder));
            self.bind_name(Some(parameter.name.as_str(self.context.syntax)));
            domains.push(domain);
        }
        Some(domains)
    }

    fn variable(&mut self, binders: &[Option<SymbolId>], symbol: SymbolId) -> Option<TermHandle> {
        if let Some(distance) = binders
            .iter()
            .rev()
            .position(|binder| *binder == Some(symbol))
        {
            return Some(
                self.arena
                    .insert(Term::Variable(u32::try_from(distance).ok()?)),
            );
        }
        self.instantiate(binders, symbol, &[])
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

    fn ty(
        &mut self,
        binders: &mut Vec<Option<SymbolId>>,
        handle: MathematicalTypeHandle,
    ) -> Option<TermHandle> {
        let context = self.context;
        let syntax = context.syntax;
        match syntax.items.mathematical_type(handle) {
            MathematicalTypeNode::Ordinary(reference) => {
                let symbol = context
                    .resolved
                    .type_symbol(context.dense_index, *reference)?;
                match context.resolved.intrinsic(symbol.raw()) {
                    Some(IntrinsicDeclaration::Strict) => {
                        let level = self.level(*reference)?;
                        Some(self.arena.insert(Term::Sort(Sort::Strict(level))))
                    }
                    Some(IntrinsicDeclaration::TypeWitness) => {
                        let level = self.level(*reference)?;
                        Some(self.arena.insert(Term::Sort(Sort::Type(level))))
                    }
                    None if matches!(
                        syntax.type_references.type_reference(*reference),
                        TypeReferenceNode::Named(_)
                    ) =>
                    {
                        self.variable(binders, symbol)
                    }
                    _ => None,
                }
            }
            MathematicalTypeNode::Arrow {
                binder,
                domain,
                codomain,
            } => {
                let domain = self.ty(binders, *domain)?;
                // An unnamed arrow still shifts every outer variable by one.
                binders.push(match binder {
                    Some(name) => Some(context.resolved.parameter_symbol(name.source_span())?),
                    None => None,
                });
                let parent = self.scope;
                self.bind_name(binder.as_ref().map(|name| name.as_str(syntax)));
                let codomain = self.ty(binders, *codomain)?;
                self.scope = parent;
                binders.pop();
                Some(self.arena.insert(Term::Pi { domain, codomain }))
            }
            MathematicalTypeNode::Application { callee, arguments } => {
                let function = self.ty(binders, *callee)?;
                self.apply(
                    binders,
                    function,
                    syntax.expressions.expression_handles(*arguments),
                )
            }
        }
    }

    fn term(
        &mut self,
        binders: &[Option<SymbolId>],
        handle: ExpressionHandle,
    ) -> Option<TermHandle> {
        let context = self.context;
        let expressions = &context.syntax.expressions;
        match expressions.expression(handle) {
            ExpressionNode::Name {
                members,
                application,
            } if expressions.identifier_path_members(*members).len() == 1 => {
                let symbol = context
                    .resolved
                    .expression_symbol(context.dense_index, handle)?;
                match application {
                    None => self.variable(binders, symbol),
                    Some(app) if app.lifetime_arguments.is_empty() && !app.member.is_valid() => {
                        self.instantiate(binders, symbol, &app.arguments)
                    }
                    _ => None,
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
                    return None;
                }
                let function = if call.machine_arguments.is_empty() {
                    self.term(binders, call.callee)?
                } else {
                    let ExpressionNode::Name {
                        members,
                        application: None,
                    } = expressions.expression(call.callee)
                    else {
                        return None;
                    };
                    if expressions.identifier_path_members(*members).len() != 1 {
                        return None;
                    }
                    let symbol = context
                        .resolved
                        .expression_symbol(context.dense_index, call.callee)?;
                    self.instantiate(binders, symbol, &call.machine_arguments)?
                };
                self.apply(
                    binders,
                    function,
                    expressions.expression_handles(call.arguments),
                )
            }
            _ => None,
        }
    }
}
