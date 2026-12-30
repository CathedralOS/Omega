// Levels are substituted by the kernel. Carrier parameters are ordinary
// binders. Preserve their written order for explicit applications.
use super::*;
use syntax_trees::expression::StaticMachineArgument;
use syntax_trees::item::{TypeParameter, TypeParameterKind};

#[derive(Clone, Copy)]
pub(super) enum Parameter {
    Level,
    Carrier(Option<u32>),
}

pub(super) struct Definition {
    pub(super) index: u32,
    pub(super) layout: std::ops::Range<usize>,
}

pub(super) fn has_carrier(context: &SideTableContext<'_>, parameters: &[TypeParameter]) -> bool {
    parameters.iter().any(|parameter| {
        let TypeParameterKind::Value { type_reference } = parameter.kind else {
            return false;
        };
        matches!(
            context
                .resolved
                .type_symbol(context.dense_index, type_reference)
                .and_then(|symbol| context.resolved.intrinsic(symbol.raw())),
            Some(IntrinsicDeclaration::TypeWitness)
        )
    })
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
                    let level_index = match &level {
                        Level::Parameter(index) => Some(*index),
                        _ => None,
                    };
                    self.carriers.push((symbol, level.clone()));
                    let domain = self.arena.insert(Term::Sort(Sort::Type(level)));
                    domains.push(domain);
                    binders.push(Some(symbol));
                    self.bind_name(domain, Some(parameter.name.as_str(self.context.syntax)));
                    self.layouts.push(Parameter::Carrier(level_index));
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
        let layout = &self.layouts[definition.layout.clone()];
        // Only leading levels can be omitted. Recover them from declared
        // carrier universes, without consulting the definition body.
        let omitted = layout.len().checked_sub(arguments.len())?;
        if !layout[..omitted]
            .iter()
            .all(|p| matches!(p, Parameter::Level))
        {
            return None;
        }
        let mut levels = vec![None; omitted];
        let mut carriers = Vec::new();
        for (&slot, argument) in layout[omitted..].iter().zip(arguments) {
            match slot {
                Parameter::Level => levels.push(Some(self.static_level(argument)?)),
                Parameter::Carrier(parameter) => {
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
                    let (_, level) = self.carriers.iter().find(|(id, _)| *id == carrier)?;
                    if let Some(index) = parameter
                        && let Some(inferred) = levels[..omitted].get_mut(index as usize)
                    {
                        if inferred.as_ref().is_some_and(|previous| previous != level) {
                            return None;
                        }
                        *inferred = Some(level.clone());
                    }
                    carriers.push(carrier);
                }
            }
        }
        let levels = levels.into_iter().collect::<Option<Vec<_>>>()?;
        let mut function = self.arena.insert(Term::Constant {
            declaration: definition.index,
            levels,
        });
        for carrier in carriers {
            let argument = self.variable(binders, carrier)?;
            function = self.arena.insert(Term::Apply { function, argument });
        }
        Some(function)
    }
}
