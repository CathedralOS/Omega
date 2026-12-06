use super::*;
use crate::source_state::callable_copies::{TypeCopy, TypeRemap};

pub struct TypeExpressionCopy {
    pub source: TypeReferenceHandle,
    pub destination: TypeReferenceHandle,
    pub expression: crate::source_state::expression::ExpressionCopy,
    /// A callable contract or callee graph, rather than a const type root.
    pub contract_expression: bool,
}

impl TypeCopy<'_, '_, '_> {
    pub(crate) fn ty(&mut self, reference: TypeReferenceHandle) -> TypeReferenceHandle {
        if !reference.is_valid() {
            return reference;
        }
        if let Some((_, copied)) = self.types.iter().find(|(source, _)| *source == reference) {
            return *copied;
        }
        let copied = self
            .target
            .type_reference_table
            .insert(TypeReferenceNode::Unit);
        self.types.push((reference, copied));
        let node = match self
            .source
            .type_reference_table
            .type_reference(reference)
            .clone()
        {
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => TypeReferenceNode::Reference {
                referee: self.ty(referee),
                access,
                lifetime,
            },
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let base_type = self.ty(base_type);
                let constraints = self.constraints(constraints);
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                }
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let element_type = self.ty(element_type);
                let length = match length {
                    FixedArrayLength::Expression(argument) => {
                        FixedArrayLength::Expression(self.ty(argument))
                    }
                    other => other,
                };
                TypeReferenceNode::FixedArray {
                    element_type,
                    length,
                }
            }
            TypeReferenceNode::Slice { element_type } => TypeReferenceNode::Slice {
                element_type: self.ty(element_type),
            },
            TypeReferenceNode::Generic {
                base_symbol,
                base_name,
                lifetime_arguments,
                arguments,
            } => TypeReferenceNode::Generic {
                base_symbol,
                base_name,
                lifetime_arguments,
                arguments: self.type_span(arguments),
            },
            TypeReferenceNode::Callable { contract } => TypeReferenceNode::Callable {
                contract: self.contract(contract),
            },
            TypeReferenceNode::ConstExpression(expression) => {
                let expression = self.expression_graph(expression);
                let root = expression.root;
                self.records.push(TypeExpressionCopy {
                    source: reference,
                    destination: copied,
                    expression,
                    contract_expression: false,
                });
                TypeReferenceNode::ConstExpression(root)
            }
            TypeReferenceNode::Named { symbol, name } => TypeReferenceNode::Named { symbol, name },
            TypeReferenceNode::Unit => TypeReferenceNode::Unit,
        };
        *self
            .target
            .type_reference_table
            .type_references
            .get_mut(copied) = node;
        self.target.type_reference_table.renamed_row(copied, None);
        let argument = self
            .source
            .type_reference_table
            .array_extent_argument(reference);
        if argument.is_valid() {
            let argument = self.ty(argument);
            self.target
                .type_reference_table
                .retain_array_extent_argument(copied, argument)
                .expect("copied array extent child");
        }
        if let Some((family, argument)) = self
            .source
            .type_reference_table
            .integer_family_argument(reference)
        {
            let argument = self.ty(argument);
            self.target
                .type_reference_table
                .retain_integer_family_argument(copied, family, argument)
                .expect("copied integer family width child");
        }
        let source_owner = Handle::from_parts(reference.arena_index(), reference.generation());
        let target_owner = Handle::from_parts(copied.arena_index(), copied.generation());
        let source = &self.source.type_reference_table;
        let target = &mut self.target.type_reference_table;
        let span = *source.constant_origin_spans.get(source_owner);
        *target.constant_origin_spans.get_mut(target_owner) = target
            .constant_origins
            .insert_many(source.constant_origins.span_or_empty(span).iter().copied());
        *target.operand_lifetime_owners.get_mut(Handle::from_parts(
            copied.arena_index(),
            copied.generation(),
        )) = source.operand_lifetime_owner(reference);
        let span = target
            .operand_lifetimes
            .insert_many(source.operand_lifetimes(reference).iter().copied());
        *target.operand_lifetime_spans.get_mut(Handle::from_parts(
            copied.arena_index(),
            copied.generation(),
        )) = span;
        target.set_operand_origin(copied, source.operand_origin(reference));
        let applications = source
            .type_alias_applications(reference)
            .cloned()
            .collect::<Vec<_>>();
        for application in applications {
            let copied_application = self.ty(application.application);
            let (arguments, lifetime_arguments) = match self
                .target
                .type_reference_table
                .type_reference(copied_application)
            {
                TypeReferenceNode::Generic {
                    arguments,
                    lifetime_arguments,
                    ..
                } => (*arguments, lifetime_arguments.clone()),
                TypeReferenceNode::Named { .. } => (HandleSpan::empty(), Vec::new()),
                _ => unreachable!("retained alias application keeps its declaration head"),
            };
            self.target
                .type_reference_table
                .retain_type_alias_application(
                    crate::source_state::type_aliases::TypeAliasApplication {
                        instance: copied,
                        application: copied_application,
                        arguments,
                        lifetime_arguments,
                        ..application
                    },
                );
        }
        copied
    }

    pub(crate) fn type_span(
        &mut self,
        span: HandleSpan<TypeReferenceHandle>,
    ) -> HandleSpan<TypeReferenceHandle> {
        let references = self
            .source
            .type_reference_table
            .type_reference_handles(span)
            .to_vec();
        assert_eq!(
            references.len(),
            span.len(),
            "copied type input keeps its complete span"
        );
        let copied = references
            .into_iter()
            .map(|reference| self.ty(reference))
            .collect::<Vec<_>>();
        self.target
            .type_reference_table
            .insert_type_reference_handles(copied)
    }

    fn constraints(
        &mut self,
        span: HandleSpan<TypeConstraintNode>,
    ) -> HandleSpan<TypeConstraintNode> {
        let constraints = self.source.type_reference_table.constraints(span).to_vec();
        assert_eq!(
            constraints.len(),
            span.len(),
            "copied constraints keep their complete span"
        );
        let mut copied = Vec::with_capacity(constraints.len());
        for constraint in constraints {
            copied.push(match constraint {
                TypeConstraintNode::Domain(mut domain) => {
                    domain.arguments = domain
                        .arguments
                        .into_iter()
                        .map(|argument| self.ty(argument))
                        .collect();
                    TypeConstraintNode::Domain(domain)
                }
                other => other,
            });
        }
        self.target
            .type_reference_table
            .constraints
            .insert_many(copied)
    }
}

impl TypeRemap<'_, '_> {
    pub(crate) fn ty(&mut self, reference: TypeReferenceHandle) {
        if !reference.is_valid() || self.types.contains(&reference) {
            return;
        }
        self.types.push(reference);
        let lifetimes = self
            .target
            .type_reference_table
            .operand_lifetimes(reference);
        if !lifetimes.is_empty() {
            let mut changed = false;
            let remapped_lifetimes = lifetimes
                .iter()
                .map(|region| {
                    let declaration = remapped(region.declaration, self.symbols);
                    changed |= declaration != region.declaration;
                    crate::source_state::type_identity::LifetimeParameterIdentity {
                        declaration,
                        ordinal: region.ordinal,
                    }
                })
                .collect::<Vec<_>>();
            if changed {
                let _ = self
                    .target
                    .type_reference_table
                    .retain_operand_lifetimes(reference, remapped_lifetimes);
            }
        }
        let argument = self
            .target
            .type_reference_table
            .array_extent_argument(reference);
        if argument.is_valid() {
            self.ty(argument);
        }
        if let Some((_, argument)) = self
            .target
            .type_reference_table
            .integer_family_argument(reference)
        {
            self.ty(argument);
        }
        let applications = self
            .target
            .type_reference_table
            .type_alias_applications(reference)
            .map(|application| application.application)
            .collect::<Vec<_>>();
        for application in applications {
            self.ty(application);
        }
        let node = self
            .target
            .type_reference_table
            .type_reference(reference)
            .clone();
        match node {
            TypeReferenceNode::Reference { referee, .. } => self.ty(referee),
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                self.ty(base_type);
                for constraint in self
                    .target
                    .type_reference_table
                    .constraints(constraints)
                    .to_vec()
                {
                    if let TypeConstraintNode::Domain(domain) = constraint {
                        for argument in domain.arguments {
                            self.ty(argument);
                        }
                    }
                }
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                self.ty(element_type);
                if let FixedArrayLength::Expression(argument) = length {
                    self.ty(argument);
                }
                let symbol = match length {
                    FixedArrayLength::ConstParameter { symbol, .. } => Some((symbol, false)),
                    FixedArrayLength::ConstCall { machine, .. } => Some((machine, true)),
                    _ => None,
                };
                if let Some((symbol, call)) = symbol {
                    let TypeReferenceNode::FixedArray { length, .. } = self
                        .target
                        .type_reference_table
                        .type_references
                        .get_mut(reference)
                    else {
                        unreachable!();
                    };
                    match length {
                        FixedArrayLength::ConstParameter {
                            symbol: current, ..
                        } if !call => *current = remapped(symbol, self.symbols),
                        FixedArrayLength::ConstCall { machine, .. } if call => {
                            *machine = remapped(symbol, self.symbols)
                        }
                        _ => unreachable!(),
                    }
                }
            }
            TypeReferenceNode::Slice { element_type } => self.ty(element_type),
            TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                ..
            } => {
                for argument in self
                    .target
                    .type_reference_table
                    .type_reference_handles(arguments)
                    .to_vec()
                {
                    self.ty(argument);
                }
                let TypeReferenceNode::Generic {
                    base_symbol: current,
                    ..
                } = self
                    .target
                    .type_reference_table
                    .type_references
                    .get_mut(reference)
                else {
                    unreachable!();
                };
                *current = remapped(base_symbol, self.symbols);
            }
            TypeReferenceNode::Callable { contract } => self.contract(contract),
            TypeReferenceNode::ConstExpression(expression) => self.expression(expression),
            TypeReferenceNode::Named { symbol, .. } => {
                let TypeReferenceNode::Named {
                    symbol: current, ..
                } = self
                    .target
                    .type_reference_table
                    .type_references
                    .get_mut(reference)
                else {
                    unreachable!();
                };
                *current = remapped(symbol, self.symbols);
                self.target
                    .type_reference_table
                    .renamed_row(reference, Some(symbol));
            }
            TypeReferenceNode::Unit => {}
        }
    }
}
