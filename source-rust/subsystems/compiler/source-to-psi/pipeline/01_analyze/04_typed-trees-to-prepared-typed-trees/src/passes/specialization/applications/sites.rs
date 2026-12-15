//! Call-site discovery and target inspection for generic specialization.

use crate::source_state::data::TypeParameterKind;
use crate::source_state::domain::ProofFact;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument};
use crate::source_state::references::StaticArgumentCall;
use crate::source_state::statement::{StatementHandle, StatementNode};
use crate::source_state::static_applications::{
    StaticMachineApplicationHandle, StaticMachineBindingValue,
};
use crate::source_state::types::TypeReferenceHandle;
use crate::source_state::{StaticRequirementDispatch, SubtreeEdges, TypedTrees};
use source_text::SourceSpan;
use symbols::{SymbolHandle, SymbolKind};

/// A call or applied machine value as the trees hold one: an expression, a
/// statement that discards the result, or a runtime machine value applying a
/// generic machine.
#[derive(Clone, Copy)]
pub(super) enum Site {
    Expression(ExpressionHandle),
    Statement(StatementHandle),
    MachineValue(ExpressionHandle),
}

/// What a call applies: its target, its static application, and whether the
/// call is selected some other way, which is not this pass's request: a
/// Build selection, or a requirement dispatch that does not enter the
/// machine realizing the requirement. A dispatched call that does enter it
/// (`Selected::value::<7>(7)` once `Selected` is known) applies that machine
/// like any authored call. Declaration-query ownership is read before
/// specializing.
pub(super) struct Applied {
    pub(super) target: SymbolHandle,
    pub(super) application: StaticMachineApplicationHandle,
    pub(super) selected_otherwise: bool,
}

impl Site {
    pub(super) fn call(self, program: &TypedTrees) -> Option<StaticArgumentCall<'_>> {
        match self {
            Self::Expression(handle) => {
                let ExpressionNode::Call(call) = program.expression_table.expression(handle) else {
                    return None;
                };
                Some(StaticArgumentCall::Expression(handle, call))
            }
            Self::Statement(handle) => Some(StaticArgumentCall::Statement(
                program.statement_table.statement(handle).as_call()?,
            )),
            Self::MachineValue(_) => None,
        }
    }

    pub(super) fn applied(self, program: &TypedTrees) -> Option<Applied> {
        if let Self::MachineValue(handle) = self {
            let ExpressionNode::MachineValue(value) = program.expression_table.expression(handle)
            else {
                return None;
            };
            return Some(Applied {
                target: value.selected.symbol,
                application: value.application,
                selected_otherwise: false,
            });
        }
        let call = self.call(program)?;
        let elsewhere = |dispatch: &Option<StaticRequirementDispatch>, target| {
            dispatch
                .as_ref()
                .is_some_and(|dispatch| dispatch.realization_state != target)
        };
        let (target, selected_otherwise) = match &call {
            StaticArgumentCall::Expression(_, call) => (
                call.target_symbol,
                elsewhere(&call.static_requirement_dispatch, call.target_symbol),
            ),
            StaticArgumentCall::Statement(call) => (
                call.target_symbol,
                elsewhere(&call.static_requirement_dispatch, call.target_symbol),
            ),
        };
        Some(Applied {
            target,
            application: call.application(),
            selected_otherwise,
        })
    }

    pub(super) fn source_span(self, program: &TypedTrees) -> SourceSpan {
        match self {
            Self::Expression(handle) | Self::MachineValue(handle) => {
                program.expression_table.source_span(handle)
            }
            Self::Statement(handle) => program
                .statement_table
                .statement(handle)
                .as_call()
                .map(|call| call.source_span)
                .unwrap_or_default(),
        }
    }

    pub(super) fn requirement_application(self, program: &TypedTrees) -> TypeReferenceHandle {
        match self.call(program) {
            Some(StaticArgumentCall::Expression(_, call)) => call.requirement_application,
            Some(StaticArgumentCall::Statement(_)) => TypeReferenceHandle::invalid(),
            None => TypeReferenceHandle::invalid(),
        }
    }

    pub(super) fn static_fields_mut(
        self,
        program: &mut TypedTrees,
    ) -> Option<StaticCallFields<'_>> {
        match self {
            Self::Expression(handle) => {
                let ExpressionNode::Call(call) = program.expression_table.expression_mut(handle)
                else {
                    return None;
                };
                Some(StaticCallFields {
                    target: &mut call.target_symbol,
                    parameter: &mut call.static_machine_parameter,
                    arguments: &mut call.machine_arguments,
                    runtime_arguments: &mut call.arguments,
                })
            }
            Self::Statement(handle) => {
                let call = program.statement_table.call_mut(handle)?;
                Some(StaticCallFields {
                    target: &mut call.target_symbol,
                    parameter: &mut call.static_machine_parameter,
                    arguments: &mut call.machine_arguments,
                    runtime_arguments: &mut call.arguments,
                })
            }
            Self::MachineValue(_) => None,
        }
    }

    /// A generated machine consumes the static arguments of the call that enters it.
    pub(super) fn enter(self, program: &mut TypedTrees, target: SymbolHandle) {
        if let Self::MachineValue(handle) = self {
            if let ExpressionNode::MachineValue(value) =
                program.expression_table.expression_mut(handle)
            {
                value.selected.symbol = target;
            }
            return;
        }
        if let Some(call) = self.static_fields_mut(program) {
            *call.target = target;
            *call.arguments = Box::new([]);
        }
    }

    /// Enter a specialized machine whose runtime-value generic binders were
    /// promoted to leading ordinary parameters, prepending each runtime subject
    /// to the call's argument list.
    pub(super) fn enter_with_runtime_arguments(
        self,
        program: &mut TypedTrees,
        target: SymbolHandle,
        application: StaticMachineApplicationHandle,
    ) {
        let (existing, is_statement) = match self.call(program) {
            Some(StaticArgumentCall::Expression(_, call)) => (call.arguments, false),
            Some(StaticArgumentCall::Statement(call)) => (call.arguments, true),
            None => {
                self.enter(program, target);
                return;
            }
        };

        // Synthesizing a name can grow the expression table. Keep only spans
        // across insertions and append directly to the owning handle column.
        let bindings = program
            .expression_table
            .static_machine_application(application)
            .bindings;
        let binding_count = program
            .expression_table
            .static_machine_binding_snapshot(bindings)
            .len();
        let mut arguments = arena::HandleSpan::empty();
        for position in 0..binding_count {
            let StaticMachineBindingValue::RuntimeValue {
                subject,
                expression,
                ..
            } = program
                .expression_table
                .static_machine_binding_snapshot(bindings)[position]
                .value
            else {
                continue;
            };
            let argument = if expression.is_valid() {
                expression
            } else {
                runtime_subject_expression(program, subject)
            };
            if is_statement {
                program
                    .statement_table
                    .push_expression_handle(&mut arguments, argument);
            } else {
                program
                    .expression_table
                    .push_expression_handle(&mut arguments, argument);
            }
        }
        if arguments.is_empty() {
            self.enter(program, target);
            return;
        }
        for position in 0..existing.len() {
            if is_statement {
                let argument = program.statement_table.expression_handles(existing)[position];
                program
                    .statement_table
                    .push_expression_handle(&mut arguments, argument);
            } else {
                let argument = program.expression_table.expression_handles(existing)[position];
                program
                    .expression_table
                    .push_expression_handle(&mut arguments, argument);
            }
        }
        if let Some(call) = self.static_fields_mut(program) {
            *call.target = target;
            *call.arguments = Box::new([]);
            *call.runtime_arguments = arguments;
        }
    }
}

fn runtime_subject_expression(program: &mut TypedTrees, subject: SymbolHandle) -> ExpressionHandle {
    let name = crate::source_state::name::Identifier::generated(program.symbols.name(subject));
    let mut members = arena::HandleSpan::empty();
    program
        .expression_table
        .push_name_path_member(&mut members, name);
    let mut member_symbols = arena::HandleSpan::empty();
    program
        .expression_table
        .push_name_path_member_symbol(&mut member_symbols, subject);
    program.expression_table.insert(ExpressionNode::Name(
        crate::source_state::expression::TableNamePath::new(
            members,
            member_symbols,
            subject,
            subject,
        ),
    ))
}

pub(super) struct StaticCallFields<'a> {
    pub(super) target: &'a mut SymbolHandle,
    pub(super) parameter: &'a mut SymbolHandle,
    pub(super) arguments: &'a mut Box<[StaticMachineArgument]>,
    runtime_arguments: &'a mut arena::HandleSpan<ExpressionHandle>,
}

/// Collect finite-family `MachineValue`s in constant declarations' initializers
/// so `const CHOSEN: FamilyRow = Selected::row;` specializes and lowers
/// alongside machine bodies.
pub(super) fn const_finite_family_sites(program: &TypedTrees) -> Vec<(SymbolHandle, Site)> {
    if !program
        .runtime_callable_contracts
        .iter()
        .any(|(_, contract)| !contract.signature.type_parameters.is_empty())
    {
        return Vec::new();
    }
    let mut sites = Vec::new();
    for constant in program.const_declarations() {
        for root in [
            constant.authored_initializer,
            constant.materialized_initializer,
            constant.evaluation_expression,
        ] {
            if !root.is_valid() {
                continue;
            }
            program.subtree_for_each(root, SubtreeEdges::default(), |handle, node| {
                if let ExpressionNode::MachineValue(value) = node
                    && is_finite_family_machine_value(program, value.type_reference)
                {
                    sites.push((constant.symbol, Site::MachineValue(handle)));
                }
            });
        }
    }
    sites
}

#[cfg(test)]
pub(super) fn call_sites(program: &TypedTrees, position: usize) -> Vec<Site> {
    let mut sites = Vec::new();
    collect_call_sites(program, position, &mut sites);
    sites
}

/// Append every call written in the bodies and contracts of the machine at
/// `position` into `sites`, allowing callers to reuse one scratch buffer across
/// machines.
pub(super) fn collect_call_sites(program: &TypedTrees, position: usize, sites: &mut Vec<Site>) {
    let machine = &program.machines()[position];
    let visit_root = |root: ExpressionHandle, sites: &mut Vec<Site>| {
        if !root.is_valid() {
            return;
        }
        program.subtree_for_each(root, SubtreeEdges::default(), |handle, node| match node {
            ExpressionNode::Call(_) => sites.push(Site::Expression(handle)),
            ExpressionNode::MachineValue(value)
                if (value.application.is_valid()
                    && !program
                        .expression_table
                        .static_machine_application_arguments(value.application)
                        .is_empty())
                    || is_finite_family_machine_value(program, value.type_reference) =>
            {
                sites.push(Site::MachineValue(handle));
            }
            _ => {}
        });
    };
    for state in program.machine_states(machine) {
        // A statement call inside a block value is a site of its own. The
        // subtree walk below reaches a block's expressions from the
        // statement that holds it.
        for handle in program.body_statement_handles(state.statement_nodes) {
            if program
                .statement_table
                .statement(handle)
                .as_call()
                .is_some()
            {
                sites.push(Site::Statement(handle));
            }
        }
        for handle in state.statement_nodes.handles() {
            let statement = program.statement_table.statement(handle);
            for (_, root) in program.tables.expression_roots(statement) {
                visit_root(root, sites);
            }
            // A scalar value pattern (`transition count { 1 -> ... }`) owns
            // its own equality test, separate from the combined guard. Over
            // a qualified subject that test calls a generic domain operator
            // such as `Wrapping::eq_plain_right<T>`, which must be applied
            // here like the same comparison written in a guard.
            if let StatementNode::Transition(transition) = statement {
                for pattern in program
                    .statement_table
                    .transition_patterns(transition.patterns)
                {
                    visit_root(pattern.pattern.condition, sites);
                }
            }
        }
        // A clause names the closed application of a machine generic over
        // types or scalar constants, as a body does
        // (`ensures |proof|::Identity::<Nat>(count::<u64>(nil), zero)`). A
        // clause applying a machine generic over machines keeps naming the
        // template, which the mathematical signature reads as one term.
        for fact in program
            .state_contracts(state)
            .iter()
            .flat_map(|contract| program.proof_facts.span_or_empty(contract.facts))
        {
            let ProofFact::Expression(root) = fact else {
                continue;
            };
            if root.is_valid() {
                clause_sites(program, *root, sites);
            }
        }
    }
    for fact in program
        .machine_contracts(machine)
        .iter()
        .flat_map(|contract| program.proof_facts.span_or_empty(contract.facts))
    {
        let ProofFact::Expression(root) = fact else {
            continue;
        };
        if root.is_valid() {
            clause_sites(program, *root, sites);
        }
    }
}

/// Prepare computational type and scalar arguments. An abstract operation
/// supplied by a machine or evidence binder stays in the mathematical signature.
pub(super) fn clause_sites(program: &TypedTrees, root: ExpressionHandle, sites: &mut Vec<Site>) {
    program.subtree_for_each(root, SubtreeEdges::default(), |handle, node| {
        if let ExpressionNode::Call(call) = node
            && let Some((symbol, _)) = entered_machine(program, call.target_symbol)
            && let Some(machine) = program.machine_by_symbol(symbol)
        {
            let parameters = program.machine_type_parameters(machine);
            if !parameters.is_empty()
                && parameters.iter().all(|parameter| match parameter.kind {
                    TypeParameterKind::Type => true,
                    TypeParameterKind::Const { type_reference } => matches!(
                        program
                            .type_reference_table
                            .primitive_type(type_reference, &program.symbols),
                        Some(
                            crate::source_state::types::PrimitiveType::Bool
                                | crate::source_state::types::PrimitiveType::Integer(_)
                        )
                    ),
                    _ => false,
                })
            {
                sites.push(Site::Expression(handle));
            }
        }
    });
}

fn contract_is_finite_family(
    program: &TypedTrees,
    contract: crate::source_state::callable_values::RuntimeCallableContractHandle,
) -> bool {
    let Some(declaration) = program.runtime_callable_contracts.try_get(contract) else {
        return false;
    };
    !declaration.signature.type_parameters.is_empty()
        && matches!(program.finite_callable_family(contract), Ok(Some(_)))
}

fn is_finite_family_machine_value(program: &TypedTrees, carrier: TypeReferenceHandle) -> bool {
    let contract =
        super::finite_families::callable_contract_of(&program.type_reference_table, carrier);
    contract_is_finite_family(program, contract)
}

/// Resolve the owning machine and whether the call named its state.
pub(super) fn entered_machine(
    program: &TypedTrees,
    target: SymbolHandle,
) -> Option<(SymbolHandle, bool)> {
    if !target.is_valid() || !program.symbols.symbols().nodes().is_valid(target) {
        return None;
    }
    let symbol = program.symbols.get(target);
    match symbol.kind {
        SymbolKind::Machine => Some((target, false)),
        SymbolKind::State => Some((symbol.parent, true)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::types::TypeReferenceNode;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::SymbolNameRef;

    #[test]
    fn runtime_arguments_precede_existing_arguments_only_on_calls() {
        use crate::source_state::expression::TableCallExpression;
        use crate::source_state::statement::TableCall;
        use crate::source_state::static_applications::StaticMachineBinding;

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let target = builder
            .insert_children(
                root,
                [(SymbolKind::Machine, SymbolNameRef::Static("consume"))],
            )
            .handle_at(0);
        let subject = builder
            .insert_children(
                target,
                [(SymbolKind::Parameter, SymbolNameRef::Static("width"))],
            )
            .handle_at(0);
        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let expressions = &mut program.expression_table;
        let promoted = expressions.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(7),
        ));
        let ordinary = expressions.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(11),
        ));
        let application = expressions.retain_static_machine_application(
            target,
            crate::source_state::name::Identifier::generated("consume"),
            &[],
        );
        let runtime_binding = |expression| StaticMachineBinding {
            parameter: subject,
            value: StaticMachineBindingValue::RuntimeValue {
                type_reference: Default::default(),
                subject,
                expression,
            },
        };
        expressions.set_static_machine_application_bindings(
            application,
            &[
                runtime_binding(promoted),
                StaticMachineBinding {
                    parameter: subject,
                    value: StaticMachineBindingValue::Type(Default::default()),
                },
                runtime_binding(ExpressionHandle::invalid()),
            ],
        );
        let arguments = expressions.insert_expression_handles([ordinary, promoted]);
        let expression = Site::Expression(expressions.insert(ExpressionNode::Call(Box::new(
            TableCallExpression {
                arguments,
                machine_arguments: Box::new([StaticMachineArgument::default()]),
                ..Default::default()
            },
        ))));
        let value =
            Site::MachineValue(expressions.insert(ExpressionNode::MachineValue(Box::default())));
        let expression_count = expressions.expression_count();
        let arguments = program
            .statement_table
            .insert_expression_handles([ordinary, promoted]);
        let statement = Site::Statement(program.statement_table.insert(StatementNode::Call(
            Box::new(TableCall {
                arguments,
                machine_arguments: Box::new([StaticMachineArgument::default()]),
                ..Default::default()
            }),
        )));
        value.enter_with_runtime_arguments(&mut program, target, application);
        assert_eq!(value.applied(&program).unwrap().target, target);
        assert_eq!(
            program.expression_table.expression_count(),
            expression_count
        );

        for site in [expression, statement] {
            site.enter_with_runtime_arguments(&mut program, target, application);
            let arguments = match site.call(&program).unwrap() {
                StaticArgumentCall::Expression(_, call) => {
                    assert_eq!(call.target_symbol, target);
                    assert!(call.machine_arguments.is_empty());
                    program.expression_table.expression_handles(call.arguments)
                }
                StaticArgumentCall::Statement(call) => {
                    assert_eq!(call.target_symbol, target);
                    assert!(call.machine_arguments.is_empty());
                    program.statement_table.expression_handles(call.arguments)
                }
            };
            assert_eq!(arguments.len(), 4);
            assert_eq!(arguments[0], promoted);
            assert_eq!(
                program
                    .expression_table
                    .single_name_member(arguments[1])
                    .unwrap()
                    .1
                    .as_str(),
                "width"
            );
            assert_eq!(&arguments[2..], &[ordinary, promoted]);
        }
    }

    #[test]
    fn entered_machine_distinguishes_machines_states_and_invalid_symbols() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let machine = builder
            .insert_children(
                root,
                [(SymbolKind::Machine, SymbolNameRef::Static("worker"))],
            )
            .handle_at(0);
        let state = builder
            .insert_children(
                machine,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .handle_at(0);
        let program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };

        assert_eq!(entered_machine(&program, SymbolHandle::invalid()), None);
        assert_eq!(entered_machine(&program, root), None);
        assert_eq!(entered_machine(&program, machine), Some((machine, false)));
        assert_eq!(entered_machine(&program, state), Some((machine, true)));
    }

    #[test]
    fn finite_family_discovery_reaches_contracts_beyond_the_first_word() {
        use crate::source_state::callable_values::{
            RuntimeCallableContract, RuntimeCallableContractHandle,
        };
        use crate::source_state::data::TypeParameter;
        use crate::source_state::expression::{
            BinaryOperator, TableBinaryExpression, TableNamePath,
        };
        use crate::source_state::name::Identifier;
        use crate::source_state::signature::{
            SignatureContract, SignatureContractKind, StateSignature,
        };

        let mut program = TypedTrees::default();
        let boolean = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                name: Identifier::generated_static("bool"),
                symbol: SymbolHandle::invalid(),
            });
        let enabled = SymbolHandle::from_parts(1, 1);
        let type_parameters = program.data_type_parameters.insert_many([TypeParameter {
            symbol: enabled,
            name: Identifier::generated_static("enabled"),
            kind: TypeParameterKind::Value {
                type_reference: boolean,
            },
            ..Default::default()
        }]);
        let parameter = program
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                symbol: enabled,
                head_symbol: enabled,
                ..Default::default()
            }));
        let value = program
            .expression_table
            .insert(ExpressionNode::Boolean(true));
        let predicate =
            program
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    left: parameter,
                    right: value,
                    operator: BinaryOperator::Equal,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let facts = program
            .proof_facts
            .insert_many([ProofFact::Expression(predicate)]);
        let contracts = program.signature_contracts.insert_many([SignatureContract {
            kind: SignatureContractKind::Requires,
            facts,
            ..Default::default()
        }]);
        let ordinary = program
            .runtime_callable_contracts
            .insert_many(std::iter::repeat_with(RuntimeCallableContract::default).take(128));
        let contract = program
            .runtime_callable_contracts
            .insert(RuntimeCallableContract {
                signature: StateSignature {
                    type_parameters,
                    contracts,
                    ..Default::default()
                },
                ..Default::default()
            });
        assert_eq!(contract.arena_index(), 129);
        let callable = program
            .type_reference_table
            .insert(TypeReferenceNode::Callable { contract });
        let carrier = program
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: callable,
                constraints: Default::default(),
            });
        assert!(is_finite_family_machine_value(&program, carrier));
        assert!(!contract_is_finite_family(&program, ordinary.start()));
        let stale = RuntimeCallableContractHandle::from_parts(
            contract.arena_index(),
            contract.generation() + 1,
        );
        assert!(!contract_is_finite_family(&program, stale));
    }

    #[test]
    fn is_finite_family_machine_value_stops_on_constrained_type_cycles() {
        let mut program = TypedTrees::default();
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let cycle_a = program
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: unit,
                constraints: Default::default(),
            });
        let cycle_b = program
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: cycle_a,
                constraints: Default::default(),
            });
        program.type_reference_table.replace_type_reference(
            cycle_a,
            TypeReferenceNode::Constrained {
                base_type: cycle_b,
                constraints: Default::default(),
            },
        );

        assert!(!is_finite_family_machine_value(
            &program,
            TypeReferenceHandle::invalid()
        ));
        assert!(!is_finite_family_machine_value(&program, unit));
        assert!(!is_finite_family_machine_value(&program, cycle_a));
    }
}
