// Levels are substituted by the kernel. Carrier parameters are ordinary
// binders. Preserve their written order for explicit applications.
use super::*;
use syntax_trees::expression::StaticMachineArgument;
use syntax_trees::item::{TypeParameter, TypeParameterKind};

#[derive(Clone, Copy)]
pub(super) enum Parameter {
    Level,
    Carrier,
}

pub(super) struct Definition {
    pub(super) index: u32,
    pub(super) layout: std::ops::Range<usize>,
}

impl Reader<'_, '_> {
    pub(super) fn parameters(
        &mut self,
        binders: &mut Vec<Option<SymbolId>>,
        domains: &mut Vec<TermHandle>,
        parameters: &[TypeParameter],
    ) -> Option<std::ops::Range<usize>> {
        let start = self.layouts.len();
        let resolved = self.context.resolved;
        for parameter in parameters {
            let TypeParameterKind::Value { type_reference } = parameter.kind else {
                return None;
            };
            let symbol = resolved.parameter_symbol(parameter.name.source_span())?;
            let domain = resolved.type_symbol(self.context.dense_index, type_reference)?;
            match resolved.intrinsic(domain.raw())? {
                IntrinsicDeclaration::UniverseLevel => {
                    self.levels.push(symbol);
                    self.layouts.push(Parameter::Level);
                }
                IntrinsicDeclaration::TypeWitness => {
                    let level = self.level(type_reference)?;
                    domains.push(self.arena.insert(Term::Sort(Sort::Type(level))));
                    binders.push(Some(symbol));
                    self.layouts.push(Parameter::Carrier);
                }
                _ => return None,
            }
        }
        Some(start..self.layouts.len())
    }

    fn level_parameter(&self, symbol: SymbolId) -> Option<Level> {
        let position = self.levels.iter().position(|&level| level == symbol)?;
        Some(Level::Parameter(u32::try_from(position).ok()?))
    }

    pub(super) fn reference_level(&self, handle: TypeReferenceHandle) -> Option<Level> {
        let context = self.context;
        match context.syntax.type_references.type_reference(handle) {
            TypeReferenceNode::ConstExpression(expr) => {
                match context.syntax.expressions.expression(*expr) {
                    ExpressionNode::Integer(literal) => {
                        Some(Level::Constant(u32::try_from(literal.value_u64()?).ok()?))
                    }
                    ExpressionNode::Name {
                        application: None, ..
                    } => self.level_parameter(
                        context
                            .resolved
                            .expression_symbol(context.dense_index, *expr)?,
                    ),
                    _ => None,
                }
            }
            TypeReferenceNode::Named(_) => {
                self.level_parameter(context.resolved.type_symbol(context.dense_index, handle)?)
            }
            _ => None,
        }
    }

    pub(super) fn static_level(&self, argument: &StaticMachineArgument) -> Option<Level> {
        if argument.application.is_some() || argument.evidence_projection.is_some() {
            return None;
        }
        if let Some(literal) = &argument.const_literal {
            return Some(Level::Constant(u32::try_from(literal.value_u64()?).ok()?));
        }
        if argument.type_reference.is_valid() {
            return self.reference_level(argument.type_reference);
        }
        self.level_parameter(
            self.context
                .resolved
                .static_argument_symbol(self.context.dense_index, argument)?,
        )
    }

    pub(super) fn instantiate(
        &mut self,
        binders: &[Option<SymbolId>],
        symbol: SymbolId,
        arguments: &[StaticMachineArgument],
    ) -> Option<TermHandle> {
        let position = self
            .definitions
            .binary_search_by_key(&symbol, |row| row.0)
            .ok()?;
        let definition = self.definitions[position].1.as_ref()?;
        if definition.layout.len() != arguments.len() {
            return None;
        }
        let mut levels = Vec::new();
        let mut carriers = Vec::new();
        for (slot, argument) in definition.layout.clone().zip(arguments) {
            match self.layouts[slot] {
                Parameter::Level => levels.push(self.static_level(argument)?),
                Parameter::Carrier => {
                    if argument.application.is_some()
                        || argument.evidence_projection.is_some()
                        || argument.const_literal.is_some()
                    {
                        return None;
                    }
                    let carrier = self
                        .context
                        .resolved
                        .static_argument_symbol(self.context.dense_index, argument)?;
                    carriers.push(self.variable(binders, carrier)?);
                }
            }
        }
        let mut function = self.arena.insert(Term::Constant {
            declaration: definition.index,
            levels,
        });
        for argument in carriers {
            function = self.arena.insert(Term::Apply { function, argument });
        }
        Some(function)
    }
}
