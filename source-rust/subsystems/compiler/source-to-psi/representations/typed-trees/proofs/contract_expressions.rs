//! Representation-neutral query views for authored contract expressions and
//! Build selection calls.
//!
//! Downstream `build/` crates read these views instead of indexing
//! `TypedTrees.expression_table` or matching `ExpressionNode` directly.

use crate::source_state::TypedTrees;
use crate::source_state::expression::{
    BinaryOperator, BuildSelectionRequest, CompletedValueCapture, DataLayoutQueryRequest,
    ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, MemberSelection,
    UnaryOperator,
};
use crate::source_state::static_applications::StaticMachineBindingValue;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use arena::Handle;
use language_core::{
    PatternComponent, ReferenceAccess, cast_form::CastForm,
    data_layout_queries::DataLayoutQueryKind,
};
use numeric_literals::{FloatLiteral, IntegerLiteral};
use numerics::arithmetic::ArithmeticDomain;
use symbols::{BuiltinTypeAtom, SymbolHandle};

#[derive(Debug, Clone)]
pub enum ContractExpression<'a> {
    Boolean(bool),
    Integer(&'a IntegerLiteral),
    Float(&'a FloatLiteral),
    ByteSequence(&'a [u8]),
    Array(&'a [ExpressionHandle]),
    StructLiteral(ContractStructLiteral),
    Range {
        start: Option<ExpressionHandle>,
        end: Option<ExpressionHandle>,
        end_inclusive: bool,
    },
    Borrow {
        access: ReferenceAccess,
        target: ExpressionHandle,
    },
    Cast(ContractCast<'a>),
    Name(ContractName),
    Indexed {
        collection: ExpressionHandle,
        index: ExpressionHandle,
    },
    Unary {
        operator: UnaryOperator,
        operand: ExpressionHandle,
    },
    Binary(ContractBinary),
    Call(ContractCall<'a>),
    Member {
        receiver: ExpressionHandle,
        selection: MemberSelection,
    },
    Match(ContractMatch<'a>),
    SavedSubject(ContractSavedSubject),
    Unsupported,
}

#[derive(Debug, Clone, Copy)]
pub struct ContractStructField {
    pub field_symbol: SymbolHandle,
    pub value: ExpressionHandle,
}

#[derive(Debug, Clone)]
pub struct ContractStructLiteral {
    pub type_symbol: SymbolHandle,
    pub case_symbol: Option<SymbolHandle>,
    pub has_case_name: bool,
    pub has_package: bool,
    pub zero_omitted_fields: bool,
    pub plain_application: bool,
    pub fields: Vec<ContractStructField>,
}

#[derive(Debug, Clone, Copy)]
pub struct ContractCast<'a> {
    pub value: ExpressionHandle,
    pub form: CastForm,
    pub target_type: TypeReferenceHandle,
    pub result_type: TypeReferenceHandle,
    pub domain: ArithmeticDomain,
    pub semantic_domain_symbol: SymbolHandle,
    pub has_semantic_domain_spelling: bool,
    pub semantic_domain_arguments: &'a [TypeReferenceHandle],
}

#[derive(Debug, Clone, Copy)]
pub struct ContractName {
    pub symbol: SymbolHandle,
    pub reserved_result_of: SymbolHandle,
    pub has_static_application: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct ContractBinary {
    pub operator: BinaryOperator,
    pub policy: ArithmeticDomain,
    pub left: ExpressionHandle,
    pub right: ExpressionHandle,
}

#[derive(Debug, Clone, Copy)]
pub enum ContractLayoutQuery {
    Type {
        kind: DataLayoutQueryKind,
        type_reference: TypeReferenceHandle,
    },
    Unsupported,
}

#[derive(Debug, Clone)]
pub enum ContractCallTypeArguments {
    None,
    Types(Vec<TypeReferenceHandle>),
    Unsupported,
}

#[derive(Debug, Clone)]
pub struct ContractCall<'a> {
    pub callback_result_relation: SymbolHandle,
    pub layout_query: Option<ContractLayoutQuery>,
    pub target_symbol: SymbolHandle,
    pub receiver: Option<ExpressionHandle>,
    pub arguments: &'a [ExpressionHandle],
    pub exact_authored_call_target: Option<SymbolHandle>,
    pub applied_type_arguments: ContractCallTypeArguments,
    pub has_unsupported_features: bool,
    pub has_machine_arguments: bool,
    pub identity_type_argument: Option<TypeReferenceHandle>,
}

#[derive(Debug, Clone)]
pub struct ContractMatch<'a> {
    pub captures: &'a [Handle<CompletedValueCapture>],
    pub arms: Vec<ContractMatchArm>,
}

#[derive(Debug, Clone)]
pub struct ContractMatchArm {
    pub patterns: Vec<ContractMatchPattern>,
    pub guard: Option<ExpressionHandle>,
    pub value: ExpressionHandle,
}

#[derive(Debug, Clone)]
pub enum ContractMatchPattern {
    Wildcard,
    Value(ExpressionHandle),
    Destructure(ContractMatchDestructure),
}

#[derive(Debug, Clone)]
pub struct ContractMatchDestructure {
    pub has_proof_selectors: bool,
    pub head: ExpressionHandle,
    pub application_type: TypeReferenceHandle,
    pub fields: Vec<ContractMatchField>,
    pub has_rest: bool,
    pub guard: Option<ExpressionHandle>,
}

#[derive(Debug, Clone, Copy)]
pub struct ContractMatchField {
    pub field_symbol: SymbolHandle,
    pub component: PatternComponent,
    pub action: ContractMatchFieldAction,
}

#[derive(Debug, Clone, Copy)]
pub enum ContractMatchFieldAction {
    Bind,
    Equal(ExpressionHandle),
    Waive,
}

#[derive(Debug, Clone, Copy)]
pub struct ContractSavedSubject {
    pub capture: Handle<CompletedValueCapture>,
    pub pattern_head: ExpressionHandle,
    pub component: PatternComponent,
}

#[derive(Debug, Clone, Copy)]
pub struct ContractValueCapture {
    pub definition: ExpressionHandle,
    pub subject: ExpressionHandle,
    pub subject_is_valid: bool,
}

impl TypedTrees {
    /// Returns a semantic view of `expression` for contract review, or `None`
    /// when `expression` is not a valid handle in this typed forest.
    pub fn contract_expression(
        &self,
        expression: ExpressionHandle,
    ) -> Option<ContractExpression<'_>> {
        let table = &self.expression_table;
        if !table.expression_is_valid(expression) {
            return None;
        }
        Some(match table.expression(expression) {
            ExpressionNode::Boolean(value) => ContractExpression::Boolean(*value),
            ExpressionNode::Integer(literal) => ContractExpression::Integer(literal),
            ExpressionNode::Float(literal) => ContractExpression::Float(literal),
            ExpressionNode::String(bytes) => ContractExpression::ByteSequence(bytes),
            ExpressionNode::ArrayLiteral(values) => {
                ContractExpression::Array(table.expression_handles(*values))
            }
            ExpressionNode::StructLiteral(literal) => {
                let case_symbol = literal.case_symbol.filter(|symbol| symbol.is_valid());
                let plain_application = !literal.application_type.is_valid()
                    || (self
                        .type_reference_table
                        .contains_type_reference(literal.application_type)
                        && matches!(
                            self.type_reference_table
                                .type_reference(literal.application_type),
                            TypeReferenceNode::Named { symbol, .. }
                                if *symbol == literal.type_symbol
                        ));
                let fields = table
                    .struct_fields(literal.fields)
                    .iter()
                    .map(|field| ContractStructField {
                        field_symbol: field.field_symbol,
                        value: field.value,
                    })
                    .collect();
                ContractExpression::StructLiteral(ContractStructLiteral {
                    type_symbol: literal.type_symbol,
                    case_symbol,
                    has_case_name: literal.case_name.is_some(),
                    has_package: literal.package.is_some(),
                    zero_omitted_fields: literal.zero_omitted_fields,
                    plain_application,
                    fields,
                })
            }
            ExpressionNode::Range(range) => ContractExpression::Range {
                start: range.start.is_valid().then_some(range.start),
                end: range.end.is_valid().then_some(range.end),
                end_inclusive: range.end_inclusive,
            },
            ExpressionNode::Borrow(borrow) => ContractExpression::Borrow {
                access: borrow.access,
                target: borrow.target,
            },
            ExpressionNode::Cast(cast) => ContractExpression::Cast(ContractCast {
                value: cast.value,
                form: cast.form,
                target_type: cast.target_type,
                result_type: cast.result_type,
                domain: cast.domain,
                semantic_domain_symbol: cast.semantic_domain_symbol,
                has_semantic_domain_spelling: !cast.semantic_domain.is_empty(),
                semantic_domain_arguments: self
                    .type_reference_table
                    .type_reference_handles(cast.semantic_domain_arguments),
            }),
            ExpressionNode::Name(name) => ContractExpression::Name(ContractName {
                symbol: name.symbol,
                reserved_result_of: name.reserved_result_of,
                has_static_application: name.static_application.is_valid(),
            }),
            ExpressionNode::Indexed(indexed) => ContractExpression::Indexed {
                collection: indexed.collection,
                index: indexed.index,
            },
            ExpressionNode::Unary(unary) => ContractExpression::Unary {
                operator: unary.operator,
                operand: unary.operand,
            },
            ExpressionNode::Binary(binary) => ContractExpression::Binary(ContractBinary {
                operator: binary.operator,
                policy: binary.policy,
                left: binary.left,
                right: binary.right,
            }),
            ExpressionNode::Call(call) => {
                let layout_query = call.layout_query.as_deref().map(|request| {
                    let DataLayoutQueryRequest::Type { kind, operand } = request else {
                        return ContractLayoutQuery::Unsupported;
                    };
                    if !operand.type_reference.is_valid()
                        || operand.const_literal.is_some()
                        || operand.evidence_projection.is_some()
                        || call.receiver.is_valid()
                        || !call.arguments.is_empty()
                    {
                        ContractLayoutQuery::Unsupported
                    } else {
                        ContractLayoutQuery::Type {
                            kind: *kind,
                            type_reference: operand.type_reference,
                        }
                    }
                });
                let exact_authored_call_target = call
                    .authored_call_binding
                    .as_ref()
                    .filter(|binding| {
                        binding.selected == call.target_symbol
                            && binding.original == binding.selected
                    })
                    .map(|binding| binding.selected);
                let applied_type_arguments = if call.authored_machine_application.is_valid() {
                    let application =
                        table.static_machine_application(call.authored_machine_application);
                    let bindings = table
                        .static_machine_application_bindings(call.authored_machine_application);
                    let pure_types = bindings
                        .iter()
                        .map(|binding| match binding.value {
                            StaticMachineBindingValue::Type(reference) => Some(reference),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                        .filter(|types| {
                            !types.is_empty()
                                && types.len() == application.arguments.len()
                                && application.selected_machine_arguments.is_empty()
                                && application.input_selections.is_empty()
                                && application.lifetime_bindings.is_empty()
                                && application.conformance_selection.is_none()
                                && !application.callable_contract_source.is_valid()
                                && application.source_record_receiver.is_none()
                                && application.forwarded_machine_binders.is_empty()
                        });
                    if let Some(types) = pure_types {
                        ContractCallTypeArguments::Types(types)
                    } else if !application.arguments.is_empty()
                        || !application.selected_machine_arguments.is_empty()
                        || !application.input_selections.is_empty()
                        || !application.bindings.is_empty()
                        || !application.lifetime_bindings.is_empty()
                        || application.conformance_selection.is_some()
                        || application.callable_contract_source.is_valid()
                        || application.source_record_receiver.is_some()
                        || !application.forwarded_machine_binders.is_empty()
                    {
                        ContractCallTypeArguments::Unsupported
                    } else {
                        ContractCallTypeArguments::None
                    }
                } else {
                    ContractCallTypeArguments::None
                };
                let has_unsupported_features = call.runtime_call.is_some()
                    || call.static_machine_parameter.is_valid()
                    || call.static_requirement_dispatch.is_some()
                    || !call.evidence_arguments.is_empty()
                    || call.quotient_operation.is_some()
                    || call.private_layout_operation.is_some()
                    || call.installed_interrupt_operation.is_some()
                    || call.native_code_layout.is_some()
                    || call.exact_coercion_target.is_valid()
                    || call.requirement_application.is_valid()
                    || call.build_selection.is_valid();
                let identity_type_argument = match call.machine_arguments.as_ref() {
                    [argument]
                        if call.arguments.len() == 2
                            && argument.type_reference.is_valid()
                            && argument.const_literal.is_none()
                            && argument.evidence_projection.is_none()
                            && !argument.authored_machine_application.is_valid()
                            && argument.application.is_none() =>
                    {
                        Some(argument.type_reference)
                    }
                    _ => None,
                };
                ContractExpression::Call(ContractCall {
                    callback_result_relation: call.callback_result_relation,
                    layout_query,
                    target_symbol: call.target_symbol,
                    receiver: call.receiver.is_valid().then_some(call.receiver),
                    arguments: table.expression_handles(call.arguments),
                    exact_authored_call_target,
                    applied_type_arguments,
                    has_unsupported_features,
                    has_machine_arguments: !call.machine_arguments.is_empty(),
                    identity_type_argument,
                })
            }
            ExpressionNode::Member(member) => ContractExpression::Member {
                receiver: member.receiver,
                selection: member.selection,
            },
            ExpressionNode::Match(dispatch) => {
                let captures = table.match_captures(*dispatch);
                let arms = table
                    .match_arms(dispatch.arms)
                    .iter()
                    .map(|arm| {
                        let patterns = table
                            .match_patterns(arm.patterns)
                            .iter()
                            .map(|pattern| match pattern {
                                MatchPattern::Wildcard => ContractMatchPattern::Wildcard,
                                MatchPattern::Value(value) => ContractMatchPattern::Value(*value),
                                MatchPattern::Destructure(destructure) => {
                                    let fields = table
                                        .match_fields(destructure.fields)
                                        .iter()
                                        .map(|field| ContractMatchField {
                                            field_symbol: field.field_symbol,
                                            component: field.component,
                                            action: match &field.action {
                                                MatchFieldAction::Bind(_) => {
                                                    ContractMatchFieldAction::Bind
                                                }
                                                MatchFieldAction::Equal(value) => {
                                                    ContractMatchFieldAction::Equal(*value)
                                                }
                                                MatchFieldAction::Waive => {
                                                    ContractMatchFieldAction::Waive
                                                }
                                            },
                                        })
                                        .collect();
                                    ContractMatchPattern::Destructure(ContractMatchDestructure {
                                        has_proof_selectors: !table
                                            .match_proof_selectors(destructure.proof_selectors)
                                            .is_empty(),
                                        head: destructure.head,
                                        application_type: destructure.application_type,
                                        fields,
                                        has_rest: destructure.has_rest,
                                        guard: destructure
                                            .guard
                                            .is_valid()
                                            .then_some(destructure.guard),
                                    })
                                }
                            })
                            .collect();
                        ContractMatchArm {
                            patterns,
                            guard: arm.guard.is_valid().then_some(arm.guard),
                            value: arm.value,
                        }
                    })
                    .collect();
                ContractExpression::Match(ContractMatch { captures, arms })
            }
            ExpressionNode::SavedSubject(saved) => {
                ContractExpression::SavedSubject(ContractSavedSubject {
                    capture: saved.capture,
                    pattern_head: saved.pattern_head,
                    component: saved.component,
                })
            }
            _ => ContractExpression::Unsupported,
        })
    }

    /// Returns the retained constructed-value type of `expression` when valid
    /// and live in the type-reference table.
    pub fn contract_constructed_value_type(
        &self,
        expression: ExpressionHandle,
    ) -> Option<TypeReferenceHandle> {
        let table = &self.expression_table;
        if !table.expression_is_valid(expression) {
            return None;
        }
        let retained = table.constructed_value_type_reference(expression);
        (retained.is_valid() && self.type_reference_table.contains_type_reference(retained))
            .then_some(retained)
    }

    /// Reads a completed value capture for contract match subjects.
    pub fn contract_value_capture(
        &self,
        capture: Handle<CompletedValueCapture>,
    ) -> Option<ContractValueCapture> {
        let table = &self.expression_table;
        if !table.contains_value_capture(capture) {
            return None;
        }
        let completed = table.value_capture(capture);
        Some(ContractValueCapture {
            definition: completed.definition,
            subject: completed.subject,
            subject_is_valid: table.expression_is_valid(completed.subject),
        })
    }

    /// Finds the named type reference for a builtin atom, if present.
    pub fn builtin_named_type_reference(
        &self,
        atom: BuiltinTypeAtom,
    ) -> Option<TypeReferenceHandle> {
        self.symbols
            .builtin_atom_symbol(atom)
            .and_then(|symbol| self.type_reference_table.find_named_type_reference(symbol))
    }

    /// Finds the arithmetic result type reference for a builtin atom and policy.
    pub fn builtin_arithmetic_type_reference(
        &self,
        atom: BuiltinTypeAtom,
        policy: ArithmeticDomain,
    ) -> Option<TypeReferenceHandle> {
        self.symbols.builtin_atom_symbol(atom).and_then(|symbol| {
            self.type_reference_table
                .find_arithmetic_result_type_reference(symbol, policy)
        })
    }

    /// Resolves the referent type of a contract reference read, preserving
    /// exact refusal diagnostics for missing source, non-reference, or missing referent.
    pub fn contract_reference_target_type(
        &self,
        reference: Option<TypeReferenceHandle>,
    ) -> Result<TypeReferenceHandle, &'static str> {
        let reference = reference
            .filter(|value| self.type_reference_table.contains_type_reference(*value))
            .ok_or("the source type of a contract reference read")?;
        let TypeReferenceNode::Reference { referee, .. } =
            self.type_reference_table.type_reference(reference)
        else {
            return Err("the referent type of a contract reference read");
        };
        self.type_reference_table
            .contains_type_reference(*referee)
            .then_some(*referee)
            .ok_or("the declared referent of a contract reference read")
    }

    /// Collects all call expressions that carry a valid `build_selection` handle.
    pub fn build_selection_call_entries(
        &self,
    ) -> Vec<(SymbolHandle, Option<&BuildSelectionRequest>)> {
        let mut entries = Vec::new();
        for (_, expression) in self.expression_table.expression_entries() {
            let ExpressionNode::Call(call) = expression else {
                continue;
            };
            if !call.build_selection.is_valid() {
                continue;
            }
            entries.push((
                call.target_symbol,
                self.expression_table
                    .build_selection_request(call.build_selection),
            ));
        }
        entries
    }
}
