// Support for `bodies`: tracks const-indexed marker domains on immutable slots
// and checks index transport against matching indices or unconditional trait
// equalities.

use super::*;
use language_core::OperatorSpelling;
use language_core::cast_form::{CastEntryKind, CastForm};
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{
    CapabilityContractKind, Item, ItemHandle, ProofFact, StateSignature, TypeParameterKind,
};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

#[derive(Clone, Copy)]
pub(super) struct Marker {
    domain: ItemHandle, // Unique root `Item::Domain` with one const index and no facts/policy.
    index: ExpressionHandle, // Authored index expression inside the marker's type argument.
}

impl BodyLowerer<'_, '_> {
    pub(super) fn index_error(&self) -> terminal_check_tables::Refusal {
        refuse(
            self.machine_id,
            Construct::Machine,
            Unserved::Expression(
                "marker domain requires a matching index or a proved equality of its selected trait",
            ),
        )
    }

    fn marker(
        &self,
        name: &str,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Option<Marker> {
        let syntax = self.context.syntax;
        let [argument] = syntax.type_references.type_reference_handles(arguments) else {
            return None;
        };
        let TypeReferenceNode::ConstExpression(index) =
            syntax.type_references.type_reference(*argument)
        else {
            return None;
        };
        let mut matches = self
            .context
            .domain_items_named(name)
            .filter_map(|(_, _, handle)| {
                matches!(syntax.items.item(handle), Item::Domain(domain)
                    if domain.name.as_str(syntax) == name && domain.facts.is_empty()
                        && syntax.type_references.type_reference_handles(domain.index_arguments).len() == 1 && domain.alias.is_none()
                        && domain.access_policy.is_none())
                .then_some(handle)
            });
        let domain = matches.next()?;
        matches.next().is_none().then_some(Marker {
            domain,
            index: *index,
        })
    }

    pub(super) fn bind_marker(
        &mut self,
        slot: usize,
        reference: TypeReferenceHandle,
        mutable: bool,
        initializer: ExpressionHandle,
    ) -> Checked<Option<Expression>> {
        let syntax = self.context.syntax;
        if !reference.is_valid() {
            return Ok(None);
        }
        let TypeReferenceNode::Constrained { constraints, .. } =
            syntax.type_references.type_reference(reference)
        else {
            return Ok(None);
        };
        let constraints = syntax.type_references.constraints(*constraints);
        let Some(constraint) = constraints
            .iter()
            .enumerate()
            .find_map(|(index, constraint)| {
                (!constraint.arguments.is_empty()
                    && self
                        .context
                        .constraint_definition(reference, index)
                        .or_else(|| {
                            self.context
                                .domain_definition_by_name(constraint.name.as_str(syntax))
                        })
                        .is_some_and(|domain| {
                            domain.facts.is_empty()
                                && syntax
                                    .items
                                    .type_parameters(domain.type_parameters)
                                    .iter()
                                    .any(|param| {
                                        matches!(param.kind, TypeParameterKind::Const { .. })
                                    })
                        }))
                .then_some(constraint)
            })
        else {
            return Ok(None);
        };
        let Some(target) = self.marker(constraint.name.as_str(syntax), constraint.arguments) else {
            return Ok(None);
        };
        if constraints.len() != 1 || mutable || !initializer.is_valid() {
            return Err(self.index_error());
        }
        let is_marker_initializer = matches!(
            syntax.expressions.expression(initializer),
            ExpressionNode::Cast(cast_handle)
                if {
                    let cast = syntax.expressions.cast(*cast_handle);
                    matches!(
                        cast.form,
                        CastForm::Entry(entry) if entry.kind == CastEntryKind::Add
                    ) && syntax
                        .expressions
                        .identifier_path_members(cast.semantic_domain)
                        .len()
                        == 1
                }
        ) || self
            .context
            .effective_expression_symbol(self.active_spec, initializer)
            .and_then(|symbol| self.scope.lookup_symbol(symbol.raw()))
            .is_some_and(|bound_slot| {
                self.scope
                    .markers
                    .iter()
                    .any(|(bound, _)| *bound == bound_slot)
            });
        if !is_marker_initializer
            && self
                .context
                .semantic_domain_for_type_reference(reference)
                .is_some()
        {
            return Ok(None);
        }
        let value = if let ExpressionNode::Cast(cast_handle) =
            syntax.expressions.expression(initializer)
            && let cast = syntax.expressions.cast(*cast_handle)
            && let CastForm::Entry(entry) = cast.form
            && entry.kind == CastEntryKind::Add
            && let [name] = syntax
                .expressions
                .identifier_path_members(cast.semantic_domain)
        {
            let source = self
                .marker(name.as_str(syntax), cast.semantic_domain_arguments)
                .ok_or_else(|| self.index_error())?;
            self.require_transport(source, target)?;
            self.lower_expression(cast.value)?
        } else {
            self.read_marker(initializer, target)?
        };
        if value.result != self.scope.slot_type(slot) {
            return Err(self.index_error());
        }
        self.scope.markers.push((slot, target));
        Ok(Some(value))
    }

    pub(super) fn remove_marker(
        &self,
        cast: &syntax_trees::expression::TableCastExpression,
    ) -> Checked<Expression> {
        let syntax = self.context.syntax;
        if let CastForm::Entry(entry) = cast.form
            && entry.kind == CastEntryKind::Remove
            && let [name] = syntax
                .expressions
                .identifier_path_members(cast.semantic_domain)
            && let Some(target) = self.marker(name.as_str(syntax), cast.semantic_domain_arguments)
        {
            return self.read_marker(cast.value, target);
        }
        Err(self.index_error())
    }

    fn read_marker(&self, value: ExpressionHandle, target: Marker) -> Checked<Expression> {
        let slot = self
            .context
            .effective_expression_symbol(self.active_spec, value)
            .and_then(|symbol| self.scope.lookup_symbol(symbol.raw()))
            .ok_or_else(|| self.index_error())?;
        let &(_, source) = self
            .scope
            .markers
            .iter()
            .find(|(bound, _)| *bound == slot)
            .ok_or_else(|| self.index_error())?;
        self.require_transport(source, target)?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Slot(slot),
            result: self.scope.slot_type(slot),
            source: self.origin_for_expression(value),
        })
    }

    fn require_transport(&self, source: Marker, target: Marker) -> Checked<()> {
        if source.domain == target.domain && self.match_indices(source, target).is_some() {
            Ok(())
        } else {
            Err(crate::reject(
                self.machine_id,
                self.origin_for_expression(target.index),
                if source.domain == target.domain {
                    "cannot prove same-family record indices are equal: domain indices must match or follow from a selected trait equality"
                } else {
                    "domain indices must match or follow from a selected trait equality"
                },
            ))
        }
    }

    fn implementation_is_unconditional(
        &self,
        conformance: ItemHandle,
        method: &StateSignature,
    ) -> bool {
        let syntax = self.context.syntax;
        self.context.machine_plans.iter().any(|plan| {
            let MachineSource::ConformanceMember {
                conformance_item, ..
            } = plan.source
            else {
                return false;
            };
            if conformance_item != conformance {
                return false;
            }
            let Some(declaration) = self.context.machine_decl(plan.source) else {
                return false;
            };
            if declaration.name.as_str(syntax) != method.name.as_str(syntax) {
                return false;
            }
            let Some(&entry) = syntax.items.state_handles(declaration.states).first() else {
                return false;
            };
            let state = syntax.items.state(entry);
            [method.contracts, declaration.contracts, state.contracts]
                .into_iter()
                .all(|contracts| {
                    syntax
                        .items
                        .capability_contracts(contracts)
                        .iter()
                        .all(|clause| matches!(clause.kind, CapabilityContractKind::Ensures))
                })
        })
    }

    fn match_indices(&self, source: Marker, target: Marker) -> Option<()> {
        let syntax = self.context.syntax;
        let Item::Domain(domain) = syntax.items.item(source.domain) else {
            return None;
        };
        let mut indices = syntax
            .items
            .type_parameters(domain.type_parameters)
            .iter()
            .filter_map(|parameter| match parameter.kind {
                TypeParameterKind::Const { type_reference } => Some(type_reference),
                _ => None,
            });
        let TypeReferenceNode::Named(index_type) =
            syntax.type_references.type_reference(indices.next()?)
        else {
            return None;
        };
        if indices.next().is_some() {
            return None;
        }
        let machine = self.context.machine_decl(self.source)?;
        let parameters = syntax.items.type_parameters(machine.type_parameters);
        let mut suppliers =
            parameters
                .iter()
                .zip(self.spec_type_args)
                .filter_map(|(parameter, &argument)| {
                    super::super::declarations::operator_supplier(self.context, parameter, argument)
                });
        let (conformance, definition) = suppliers.next()?;
        if suppliers.next().is_some() {
            return None;
        }
        let methods: Vec<_> = syntax
            .items
            .state_signatures(definition.machines)
            .iter()
            .map(|&handle| syntax.items.state_signature(handle))
            .collect();
        if methods.iter().any(|method| {
            method.spelling.is_some() && !self.implementation_is_unconditional(conformance, method)
        }) {
            return None;
        }
        let supplier = Supplier {
            syntax,
            methods: &methods,
            parameters,
            index_type: index_type.as_str(syntax),
        };
        let mut terms = TermArena::default();
        let left = supplier.term(source.index, None, &mut terms)?;
        let right = supplier.term(target.index, None, &mut terms)?;
        if terms.eq(left, right) {
            return Some(());
        }
        supplier.methods.iter().find_map(|method| {
            (self.implementation_is_unconditional(conformance, method)
                && supplier.proves(method, &terms, left, right))
            .then_some(())
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct TermId(u32);

// Method and parameter ordinals are local to a single supplier and binder list.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TermNode {
    Parameter(usize),
    Apply(usize, [TermId; 2]),
}

#[derive(Default)]
struct TermArena {
    nodes: Vec<TermNode>,
}

impl TermArena {
    fn push(&mut self, node: TermNode) -> TermId {
        let id = TermId(u32::try_from(self.nodes.len()).expect("term arena fits in u32"));
        self.nodes.push(node);
        id
    }

    fn get(&self, id: TermId) -> TermNode {
        self.nodes[id.0 as usize]
    }

    fn eq(&self, left: TermId, right: TermId) -> bool {
        if left == right {
            return true;
        }
        match (self.get(left), self.get(right)) {
            (TermNode::Parameter(left_param), TermNode::Parameter(right_param)) => {
                left_param == right_param
            }
            (TermNode::Apply(m1, [l1, r1]), TermNode::Apply(m2, [l2, r2])) => {
                m1 == m2 && self.eq(l1, l2) && self.eq(r1, r2)
            }
            _ => false,
        }
    }

    fn matches(
        &self,
        pattern: TermId,
        actual_arena: &Self,
        actual: TermId,
        bindings: &mut [Option<TermId>],
    ) -> bool {
        match (self.get(pattern), actual_arena.get(actual)) {
            (TermNode::Parameter(position), _) => {
                let bound = *bindings[position].get_or_insert(actual);
                actual_arena.eq(bound, actual)
            }
            (TermNode::Apply(method, [p0, p1]), TermNode::Apply(other, [v0, v1])) => {
                method == other
                    && self.matches(p0, actual_arena, v0, bindings)
                    && self.matches(p1, actual_arena, v1, bindings)
            }
            _ => false,
        }
    }
}

struct Supplier<'a, 'syntax> {
    syntax: &'syntax SyntaxTrees,
    index_type: &'syntax str, // Expected carrier spelling for all operator operands and return types.
    methods: &'a [&'syntax StateSignature], // Trait methods; ordinals index `TermNode::Apply`.
    parameters: &'syntax [syntax_trees::item::TypeParameter], // Machine type params; ordinals index `TermNode::Parameter`.
}

impl Supplier<'_, '_> {
    fn is_index_type(&self, reference: TypeReferenceHandle) -> bool {
        reference.is_valid()
            && matches!(self.syntax.type_references.type_reference(reference),
            TypeReferenceNode::Named(name) if name.as_str(self.syntax) == self.index_type)
    }

    fn term(
        &self,
        handle: ExpressionHandle,
        law: Option<&StateSignature>,
        arena: &mut TermArena,
    ) -> Option<TermId> {
        let syntax = self.syntax;
        let (method, left, right) = match syntax.expressions.expression(handle) {
            ExpressionNode::Name { members, .. } => {
                let [identifier] = syntax.expressions.identifier_path_members(*members) else {
                    return None;
                };
                let name = identifier.as_str(syntax);
                let position = if let Some(law) = law {
                    syntax
                        .items
                        .state_parameters(law.parameters)
                        .iter()
                        .position(|&param| {
                            let parameter = syntax.items.state_parameter(param);
                            parameter.name.as_str(syntax) == name
                                && self.is_index_type(parameter.type_reference)
                        })?
                } else {
                    self.parameters.iter().position(|param| {
                        matches!(param.kind, TypeParameterKind::Const { type_reference } if self.is_index_type(type_reference))
                            && param.name.as_str(syntax) == name
                    })?
                };
                return Some(arena.push(TermNode::Parameter(position)));
            }
            ExpressionNode::Binary(binary) if law.is_none() => {
                let spelling = match binary.operator {
                    BinaryOperator::Add => OperatorSpelling::Add,
                    BinaryOperator::Multiply => OperatorSpelling::Multiply,
                    _ => return None,
                };
                let mut choices = self
                    .methods
                    .iter()
                    .enumerate()
                    .filter(|(_, method)| method.spelling == Some(spelling));
                let (method, _) = choices.next()?;
                if choices.next().is_some() {
                    return None;
                }
                (method, binary.left, binary.right)
            }
            ExpressionNode::Call(call) if law.is_some() && !call.receiver.is_valid() => {
                let [left, right] = syntax.expressions.expression_handles(call.arguments) else {
                    return None;
                };
                let mut choices =
                    self.methods.iter().enumerate().filter(|(_, method)| {
                        method.name.as_str(syntax) == call.target.as_str(syntax)
                    });
                let (method, _) = choices.next()?;
                if choices.next().is_some() || !call.machine_arguments.is_empty() {
                    return None;
                }
                (method, *left, *right)
            }
            _ => return None,
        };
        let signature = self.methods[method];
        let operands = syntax.items.state_parameters(signature.parameters);
        if operands.len() != 2
            || !self.is_index_type(signature.return_type)
            || !operands.iter().all(|&operand| {
                self.is_index_type(syntax.items.state_parameter(operand).type_reference)
            })
        {
            return None;
        }
        let left_term = self.term(left, law, arena)?;
        let right_term = self.term(right, law, arena)?;
        Some(arena.push(TermNode::Apply(method, [left_term, right_term])))
    }

    fn proves(
        &self,
        law: &StateSignature,
        actuals: &TermArena,
        left: TermId,
        right: TermId,
    ) -> bool {
        let syntax = self.syntax;
        let contracts = syntax.items.capability_contracts(law.contracts);
        if contracts
            .iter()
            .any(|contract| !matches!(contract.kind, CapabilityContractKind::Ensures))
        {
            return false;
        }
        contracts
            .iter()
            .flat_map(|contract| syntax.items.proof_facts(contract.facts))
            .any(|fact| {
                let ProofFact::Expression(expression) = fact else {
                    return false;
                };
                let ExpressionNode::Binary(equality) = syntax.expressions.expression(*expression)
                else {
                    return false;
                };
                if equality.operator != BinaryOperator::Equal {
                    return false;
                }
                let mut patterns = TermArena::default();
                let Some(pattern_left) = self.term(equality.left, Some(law), &mut patterns) else {
                    return false;
                };
                let Some(pattern_right) = self.term(equality.right, Some(law), &mut patterns)
                else {
                    return false;
                };
                let matches = |first, second| {
                    let mut bindings =
                        vec![None; syntax.items.state_parameters(law.parameters).len()];
                    patterns.matches(pattern_left, actuals, first, &mut bindings)
                        && patterns.matches(pattern_right, actuals, second, &mut bindings)
                };
                matches(left, right) || matches(right, left)
            })
    }
}
