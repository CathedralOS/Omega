// Named implications are transparent definitions. Preserve the written result
// separately from the body so Stage 06 must check the latter against the former.
use super::*;
use std::collections::BTreeMap;
use symbol_resolved_trees::side_table::{IntrinsicDeclaration, SymbolId};
use syntax_trees::item::{
    MathematicalDefinitionBody, MathematicalParameterHandle, MathematicalTypeHandle,
    MathematicalTypeNode,
};
use syntax_trees::types::TypeReferenceNode;

pub(in crate::side_table_lowering) fn append(
    context: &SideTableContext<'_>,
    signature: &mut MathematicalSignature,
    entry: MachineId,
    collect_mathematics: bool,
) -> Checked<()> {
    let syntax = context.syntax;
    let mut definitions = BTreeMap::new();
    for &(symbol, handle) in &context.resolved.mathematical_definitions {
        let definition = syntax.root_mathematical_definition(handle);
        let parameters = syntax.items.mathematical_parameters(definition.parameters);
        // Only the non-generic telescope quantifying directly over strict
        // propositions belongs here. Scalar predicates and type families
        // have their own lowering paths.
        if !definition.type_parameters.is_empty()
            || !parameters.iter().any(|&parameter| {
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
        let mut reader = Reader {
            context,
            definitions: &definitions,
            arena: &mut signature.arena,
        };
        let domains = reader.domains(&mut binders, parameters).ok_or_else(|| {
            Unserved::Type("named implication parameter domain").at_machine(entry)
        })?;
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
        definitions.insert(symbol, index);
        signature
            .declarations
            .push(Declaration::definition(0, result, proof));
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
    definitions: &'scope BTreeMap<SymbolId, u32>,
    context: &'scope SideTableContext<'syntax>,
    arena: &'scope mut mathematical_kernel::TermArena,
}

impl Reader<'_, '_> {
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
            domains.push(domain);
        }
        Some(domains)
    }

    fn variable(&mut self, binders: &[Option<SymbolId>], symbol: SymbolId) -> Option<TermHandle> {
        // A reference to an earlier definition is a kernel constant. Do not
        // make recursive or forward references available before their proof.
        if let Some(&declaration) = self.definitions.get(&symbol) {
            return Some(self.arena.insert(Term::Constant {
                declaration,
                levels: Vec::new(),
            }));
        }
        let distance = binders
            .iter()
            .rev()
            .position(|binder| *binder == Some(symbol))?;
        Some(
            self.arena
                .insert(Term::Variable(u32::try_from(distance).ok()?)),
        )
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
                if let Some(literal) = &argument.const_literal {
                    return Some(Level::Constant(u32::try_from(literal.value_u64()?).ok()?));
                }
                argument.type_reference
            }
            _ => return None,
        };
        if !argument.is_valid() {
            return None;
        }
        let TypeReferenceNode::ConstExpression(expression) = references.type_reference(argument)
        else {
            return None;
        };
        let ExpressionNode::Integer(literal) = syntax.expressions.expression(*expression) else {
            return None;
        };
        Some(Level::Constant(u32::try_from(literal.value_u64()?).ok()?))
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
                let codomain = self.ty(binders, *codomain)?;
                binders.pop();
                Some(self.arena.insert(Term::Pi { domain, codomain }))
            }
            MathematicalTypeNode::Application { callee, arguments } => {
                let mut function = self.ty(binders, *callee)?;
                for &input in syntax.expressions.expression_handles(*arguments) {
                    let argument = self.term(binders, input)?;
                    function = self.arena.insert(Term::Apply { function, argument });
                }
                Some(function)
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
                application: None,
            } if expressions.identifier_path_members(*members).len() == 1 => self.variable(
                binders,
                context
                    .resolved
                    .expression_symbol(context.dense_index, handle)?,
            ),
            ExpressionNode::Call(_) => {
                let call = expressions.call(handle);
                if !call.callee.is_valid()
                    || call.receiver.is_valid()
                    || call.is_runtime_invoke
                    || call.target_is_static
                    || !call.lifetime_arguments.is_empty()
                    || !call.machine_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                    || call
                        .operational_acknowledgement
                        .has_waiting_acknowledgement()
                {
                    return None;
                }
                let mut function = self.term(binders, call.callee)?;
                for &input in expressions.expression_handles(call.arguments) {
                    let argument = self.term(binders, input)?;
                    function = self.arena.insert(Term::Apply { function, argument });
                }
                Some(function)
            }
            _ => None,
        }
    }
}
