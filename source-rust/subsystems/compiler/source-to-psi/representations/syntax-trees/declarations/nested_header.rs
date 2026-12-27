// In-place binder and lifetime renaming for hoisted nested `data` headers.
//
// When a nested `data` declaration shadows an enclosing static or lifetime
// parameter, Stage 01 calls `SyntaxTrees::copy_nested_data_header` to rewrite
// references to the shadowed outer binders in the inherited telescope and
// conformance bounds while leaving the enclosing declaration's handles intact.
// Unchanged subtrees keep their existing handles without allocating new rows.

use crate::SyntaxTrees;
use crate::expression::{
    CallRow, ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, MatchSubjectCapture,
    StaticMachineArgument, StaticSymbolApplication, TableAtomicExpression, TableBinaryExpression,
    TableBlockExpression, TableBorrowExpression, TableCallExpression, TableCastExpression,
    TableDestructurePattern, TableIndexedExpression, TableMatchArm, TableMatchExpression,
    TableMatchField, TableMemberExpression, TableMembershipExpression, TableRangeExpression,
    TableRequirementBinding, TableSavedSubject, TableStructLiteral, TableStructLiteralField,
    TableUnaryExpression,
};
use crate::identifier::Identifier;
use crate::item::{
    CapabilityContract, GenericConformanceBound, MachineParameterContract, ProofFact,
    ProofMembershipFact, PropositionParameterSignature, StateParameterHandle, StateParameterNode,
    StateSignature, TypeParameter, TypeParameterKind,
};
use crate::statement::{
    RootBinding, StatementHandle, StatementNode, TableAssemblyFact, TableAssignment, TableCall,
    TableLocalData, TableProofOutputBindingStatement, TableTransition, TransitionGuardNode,
    TransitionPattern, TransitionTargetHandle, TransitionTargetNode,
};
use crate::types::{DomainConstraint, FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use arena::{Handle, HandleSpan};
use std::sync::Arc;

impl SyntaxTrees {
    /// Rewrites an enclosing `data` declaration's inherited parameter telescope
    /// and conformance bounds so references to shadowed outer static binders
    /// and lifetimes use the hoisted declaration's disambiguated spellings.
    pub fn copy_nested_data_header(
        &mut self,
        parameters: HandleSpan<TypeParameter>,
        bounds: &[GenericConformanceBound],
        binders: &[(Box<str>, Identifier)],
        lifetimes: &[(Box<str>, Identifier)],
    ) -> (Vec<TypeParameter>, Vec<GenericConformanceBound>) {
        let mut renamer = NestedHeaderRenamer {
            trees: self,
            binders: binders.to_vec(),
            lifetimes: lifetimes.to_vec(),
            match_subject_renames: Vec::new(),
        };
        let original_parameters = renamer.trees.items.type_parameters(parameters).to_vec();
        let renamed_parameters = original_parameters
            .iter()
            .map(|parameter| renamer.rewrite_type_parameter(parameter).0)
            .collect();
        let renamed_bounds = bounds
            .iter()
            .map(|bound| {
                let renamed_binder = renamer
                    .renamed_binder(&bound.binder)
                    .unwrap_or_else(|| bound.binder.clone());
                let (renamed_lifetimes, _) = renamer.rewrite_lifetimes(&bound.lifetime_arguments);
                let renamed_arguments = renamer.rewrite_type_reference_span(bound.arguments);
                GenericConformanceBound {
                    binder: renamed_binder,
                    trait_name: bound.trait_name.clone(),
                    lifetime_arguments: renamed_lifetimes,
                    arguments: renamed_arguments,
                }
            })
            .collect();
        (renamed_parameters, renamed_bounds)
    }
}

struct NestedHeaderRenamer<'trees> {
    trees: &'trees mut SyntaxTrees,
    binders: Vec<(Box<str>, Identifier)>,
    lifetimes: Vec<(Box<str>, Identifier)>,
    match_subject_renames: Vec<(Handle<MatchSubjectCapture>, Handle<MatchSubjectCapture>)>,
}

impl NestedHeaderRenamer<'_> {
    fn is_identity(&self) -> bool {
        self.binders.is_empty() && self.lifetimes.is_empty()
    }

    fn renamed_binder(&self, name: &Identifier) -> Option<Identifier> {
        if self.binders.is_empty() {
            return None;
        }
        let spelling = name.as_str(self.trees);
        self.binders.iter().find_map(|(binder, replacement)| {
            (binder.as_ref() == spelling).then(|| replacement.clone())
        })
    }

    fn renamed_lifetime(&self, name: &Identifier) -> Option<Identifier> {
        if self.lifetimes.is_empty() {
            return None;
        }
        let spelling = name.as_str(self.trees);
        self.lifetimes.iter().find_map(|(binder, replacement)| {
            (binder.as_ref() == spelling).then(|| replacement.clone())
        })
    }

    fn rewrite_lifetimes(&self, names: &[Identifier]) -> (Vec<Identifier>, bool) {
        let mut changed = false;
        let rewritten = names
            .iter()
            .map(|name| match self.renamed_lifetime(name) {
                Some(replacement) => {
                    changed = true;
                    replacement
                }
                None => name.clone(),
            })
            .collect();
        (rewritten, changed)
    }

    fn with_scoped_binders<Result>(
        &mut self,
        parameters: HandleSpan<TypeParameter>,
        lifetimes: &[Identifier],
        action: impl FnOnce(&mut Self) -> Result,
    ) -> Result {
        let filter_binders = !self.binders.is_empty() && !parameters.is_empty();
        let filter_lifetimes = !self.lifetimes.is_empty() && !lifetimes.is_empty();
        if !filter_binders && !filter_lifetimes {
            return action(self);
        }
        let saved_binders = if filter_binders {
            let previous = std::mem::take(&mut self.binders);
            let parameter_slice = self.trees.items.type_parameters(parameters);
            self.binders.extend(
                previous
                    .iter()
                    .filter(|(binder, _)| {
                        !parameter_slice
                            .iter()
                            .any(|parameter| parameter.name.as_str(self.trees) == binder.as_ref())
                    })
                    .cloned(),
            );
            Some(previous)
        } else {
            None
        };
        let saved_lifetimes = if filter_lifetimes {
            let previous = std::mem::take(&mut self.lifetimes);
            self.lifetimes.extend(
                previous
                    .iter()
                    .filter(|(binder, _)| {
                        !lifetimes
                            .iter()
                            .any(|lifetime| lifetime.as_str(self.trees) == binder.as_ref())
                    })
                    .cloned(),
            );
            Some(previous)
        } else {
            None
        };
        let result = action(self);
        if let Some(previous) = saved_binders {
            self.binders = previous;
        }
        if let Some(previous) = saved_lifetimes {
            self.lifetimes = previous;
        }
        result
    }

    fn rewrite_type_parameter(&mut self, parameter: &TypeParameter) -> (TypeParameter, bool) {
        let (kind, changed) = match &parameter.kind {
            TypeParameterKind::Type => (TypeParameterKind::Type, false),
            TypeParameterKind::SomeType => (TypeParameterKind::SomeType, false),
            TypeParameterKind::Implementation => (TypeParameterKind::Implementation, false),
            TypeParameterKind::Const { type_reference } => {
                let updated = self.rewrite_type_reference(*type_reference);
                (
                    TypeParameterKind::Const {
                        type_reference: updated,
                    },
                    updated != *type_reference,
                )
            }
            TypeParameterKind::Value { type_reference } => {
                let updated = self.rewrite_type_reference(*type_reference);
                (
                    TypeParameterKind::Value {
                        type_reference: updated,
                    },
                    updated != *type_reference,
                )
            }
            TypeParameterKind::Proof { contract } => match self.rewrite_state_signature(contract) {
                Some(updated) => (
                    TypeParameterKind::Proof {
                        contract: Arc::new(updated),
                    },
                    true,
                ),
                None => (
                    TypeParameterKind::Proof {
                        contract: Arc::clone(contract),
                    },
                    false,
                ),
            },
            TypeParameterKind::Machine { contract } => match contract {
                None => (TypeParameterKind::Machine { contract: None }, false),
                Some(MachineParameterContract::Inferred) => (
                    TypeParameterKind::Machine {
                        contract: Some(MachineParameterContract::Inferred),
                    },
                    false,
                ),
                Some(MachineParameterContract::RequirementIdentity) => (
                    TypeParameterKind::Machine {
                        contract: Some(MachineParameterContract::RequirementIdentity),
                    },
                    false,
                ),
                Some(MachineParameterContract::Structural(signature)) => {
                    match self.rewrite_state_signature(signature) {
                        Some(updated) => (
                            TypeParameterKind::Machine {
                                contract: Some(MachineParameterContract::Structural(Arc::new(
                                    updated,
                                ))),
                            },
                            true,
                        ),
                        None => (
                            TypeParameterKind::Machine {
                                contract: Some(MachineParameterContract::Structural(Arc::clone(
                                    signature,
                                ))),
                            },
                            false,
                        ),
                    }
                }
                Some(MachineParameterContract::Nominal {
                    requirement,
                    trait_arguments,
                }) => {
                    let updated_arguments = self.rewrite_type_reference_span(*trait_arguments);
                    (
                        TypeParameterKind::Machine {
                            contract: Some(MachineParameterContract::Nominal {
                                requirement: *requirement,
                                trait_arguments: updated_arguments,
                            }),
                        },
                        updated_arguments != *trait_arguments,
                    )
                }
            },
            TypeParameterKind::Proposition { contract } => match contract {
                None => (TypeParameterKind::Proposition { contract: None }, false),
                Some(signature) => {
                    let updated_parameters =
                        self.rewrite_state_parameter_span(signature.parameters);
                    let updated_result = self.rewrite_type_reference(signature.result);
                    let did_change = updated_parameters != signature.parameters
                        || updated_result != signature.result;
                    (
                        TypeParameterKind::Proposition {
                            contract: Some(PropositionParameterSignature {
                                name: signature.name.clone(),
                                parameters: updated_parameters,
                                result: updated_result,
                            }),
                        },
                        did_change,
                    )
                }
            },
        };
        (
            TypeParameter {
                name: parameter.name.clone(),
                kind,
                bounds: parameter.bounds,
            },
            changed,
        )
    }

    fn rewrite_type_parameter_span(
        &mut self,
        span: HandleSpan<TypeParameter>,
    ) -> HandleSpan<TypeParameter> {
        if span.is_empty() || self.is_identity() {
            return span;
        }
        let existing = self.trees.items.type_parameters(span).to_vec();
        let mut changed = false;
        let mut rewritten = Vec::with_capacity(existing.len());
        for parameter in &existing {
            let (updated, item_changed) = self.rewrite_type_parameter(parameter);
            changed |= item_changed;
            rewritten.push(updated);
        }
        if !changed {
            return span;
        }
        let mut new_span = HandleSpan::empty();
        for parameter in rewritten {
            new_span.push_contiguous(self.trees.items.append_type_parameter(parameter));
        }
        new_span
    }

    fn rewrite_state_signature(&mut self, signature: &StateSignature) -> Option<StateSignature> {
        debug_assert!(
            signature.default_body.is_none(),
            "data headers cannot carry trait default bodies"
        );
        self.with_scoped_binders(
            signature.type_parameters,
            &signature.lifetime_parameters,
            |this| {
                if this.is_identity() {
                    return None;
                }
                let type_parameters = this.rewrite_type_parameter_span(signature.type_parameters);
                let mut bounds_changed = false;
                let conformance_bounds: Vec<GenericConformanceBound> = signature
                    .conformance_bounds
                    .iter()
                    .map(|bound| {
                        let (lifetime_arguments, lifetimes_changed) =
                            this.rewrite_lifetimes(&bound.lifetime_arguments);
                        let arguments = this.rewrite_type_reference_span(bound.arguments);
                        bounds_changed |= lifetimes_changed || arguments != bound.arguments;
                        GenericConformanceBound {
                            binder: bound.binder.clone(),
                            trait_name: bound.trait_name.clone(),
                            lifetime_arguments,
                            arguments,
                        }
                    })
                    .collect();
                let parameters = this.rewrite_state_parameter_span(signature.parameters);
                let return_type = this.rewrite_type_reference(signature.return_type);
                let service_reaches = this.rewrite_type_reference_span(signature.service_reaches);
                let invokes = this.rewrite_type_reference_span(signature.invokes);
                let contracts = this.rewrite_capability_contract_span(signature.contracts);
                if type_parameters == signature.type_parameters
                    && !bounds_changed
                    && parameters == signature.parameters
                    && return_type == signature.return_type
                    && service_reaches == signature.service_reaches
                    && invokes == signature.invokes
                    && contracts == signature.contracts
                {
                    return None;
                }
                Some(StateSignature {
                    name: signature.name.clone(),
                    spelling: signature.spelling,
                    lifetime_parameters: signature.lifetime_parameters.clone(),
                    type_parameters,
                    conformance_bounds,
                    parameters,
                    native_callback_parameters: signature.native_callback_parameters.clone(),
                    return_type,
                    service_reach_is_installation_bound: signature
                        .service_reach_is_installation_bound,
                    service_reach_keyword_source_spans: signature
                        .service_reach_keyword_source_spans
                        .clone(),
                    service_reaches,
                    invokes,
                    suspends_keyword_source_spans: signature.suspends_keyword_source_spans.clone(),
                    blocks_keyword_source_spans: signature.blocks_keyword_source_spans.clone(),
                    suspends: signature.suspends,
                    blocks: signature.blocks,
                    suspend_modality: signature.suspend_modality,
                    block_modality: signature.block_modality,
                    admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
                    contracts,
                    default_body: signature.default_body,
                    terminates_guarantee: signature.terminates_guarantee,
                    contract_axes: signature.contract_axes,
                })
            },
        )
    }

    fn rewrite_state_parameter_span(
        &mut self,
        span: HandleSpan<StateParameterHandle>,
    ) -> HandleSpan<StateParameterHandle> {
        if span.is_empty() || self.is_identity() {
            return span;
        }
        let existing_handles = self.trees.items.state_parameters(span).to_vec();
        let mut changed = false;
        let mut rewritten = Vec::with_capacity(existing_handles.len());
        for handle in existing_handles {
            let parameter = self.trees.items.state_parameter(handle).clone();
            let updated_type = self.rewrite_type_reference(parameter.type_reference);
            if updated_type != parameter.type_reference {
                changed = true;
                rewritten.push(
                    self.trees
                        .items
                        .insert_state_parameter_node(StateParameterNode {
                            name: parameter.name,
                            type_reference: updated_type,
                            is_const: parameter.is_const,
                            is_mutable: parameter.is_mutable,
                            relevance: parameter.relevance,
                        }),
                );
            } else {
                rewritten.push(handle);
            }
        }
        if !changed {
            return span;
        }
        let mut new_span = HandleSpan::empty();
        for handle in rewritten {
            new_span.push_contiguous(self.trees.items.append_state_parameter_handle(handle));
        }
        new_span
    }

    fn rewrite_capability_contract_span(
        &mut self,
        span: HandleSpan<CapabilityContract>,
    ) -> HandleSpan<CapabilityContract> {
        if span.is_empty() || self.is_identity() {
            return span;
        }
        let existing = self.trees.items.capability_contracts(span).to_vec();
        let mut changed = false;
        let mut rewritten = Vec::with_capacity(existing.len());
        for contract in existing {
            let updated_facts = self.rewrite_proof_fact_span(contract.facts);
            changed |= updated_facts != contract.facts;
            rewritten.push(CapabilityContract {
                facts: updated_facts,
                ..contract
            });
        }
        if !changed {
            return span;
        }
        let mut new_span = HandleSpan::empty();
        for contract in rewritten {
            new_span.push_contiguous(self.trees.items.append_capability_contract(contract));
        }
        new_span
    }

    fn rewrite_proof_fact_span(&mut self, span: HandleSpan<ProofFact>) -> HandleSpan<ProofFact> {
        if span.is_empty() || self.is_identity() {
            return span;
        }
        let existing: Vec<(ProofFact, Option<source_text::SourceSpan>)> = span
            .handles()
            .map(|handle| {
                (
                    self.trees.items.proof_fact(handle).clone(),
                    self.trees.items.proof_fact_source_span(handle),
                )
            })
            .collect();
        let mut changed = false;
        let mut rewritten = Vec::with_capacity(existing.len());
        for (fact, source_span) in existing {
            let updated_fact = match fact {
                ProofFact::Expression(expression) => {
                    let updated = self.rewrite_expression(expression);
                    changed |= updated != expression;
                    ProofFact::Expression(updated)
                }
                ProofFact::Membership(membership) => {
                    let updated_value = self.rewrite_expression(membership.value);
                    let updated_arguments =
                        self.rewrite_type_reference_span(membership.domain_arguments);
                    changed |= updated_value != membership.value
                        || updated_arguments != membership.domain_arguments;
                    ProofFact::Membership(ProofMembershipFact {
                        value: updated_value,
                        domain: membership.domain,
                        domain_arguments: updated_arguments,
                    })
                }
            };
            rewritten.push((updated_fact, source_span));
        }
        if !changed {
            return span;
        }
        let mut new_span = HandleSpan::empty();
        for (fact, source_span) in rewritten {
            let handle = self.trees.items.append_proof_fact(fact);
            if let Some(span_value) = source_span {
                self.trees
                    .items
                    .set_proof_fact_source_span(handle, span_value);
            }
            new_span.push_contiguous(handle);
        }
        new_span
    }

    fn rewrite_type_reference(&mut self, handle: TypeReferenceHandle) -> TypeReferenceHandle {
        if !handle.is_valid() || self.is_identity() {
            return handle;
        }
        let node = self.trees.type_references.type_reference(handle).clone();
        match node {
            TypeReferenceNode::Named(name) => match self.renamed_binder(&name) {
                Some(replacement) => self.trees.type_references.insert_named(replacement),
                None => handle,
            },
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                let updated_referee = self.rewrite_type_reference(referee);
                let (updated_lifetime, lifetime_changed) = match lifetime {
                    Some(name) => match self.renamed_lifetime(&name) {
                        Some(replacement) => (Some(replacement), true),
                        None => (Some(name), false),
                    },
                    None => (None, false),
                };
                if updated_referee == referee && !lifetime_changed {
                    return handle;
                }
                self.trees.type_references.insert_reference_with_lifetime(
                    updated_referee,
                    access,
                    updated_lifetime,
                )
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let updated_base = self.rewrite_type_reference(base_type);
                let updated_constraints = self.rewrite_constraint_span(constraints);
                if updated_base == base_type && updated_constraints == constraints {
                    return handle;
                }
                self.trees
                    .type_references
                    .insert_constrained(updated_base, updated_constraints)
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let updated_element = self.rewrite_type_reference(element_type);
                let (updated_length, length_changed) = match length {
                    FixedArrayLength::Expression(length_type) => {
                        let updated = self.rewrite_type_reference(length_type);
                        (
                            FixedArrayLength::Expression(updated),
                            updated != length_type,
                        )
                    }
                    FixedArrayLength::ConstParameter(name) => match self.renamed_binder(&name) {
                        Some(replacement) => {
                            let named = self.trees.type_references.insert_named(replacement);
                            (FixedArrayLength::Expression(named), true)
                        }
                        None => (FixedArrayLength::ConstParameter(name), false),
                    },
                    other @ FixedArrayLength::Literal(_)
                    | other @ FixedArrayLength::ConstCall(_) => (other, false),
                };
                if updated_element == element_type && !length_changed {
                    return handle;
                }
                self.trees
                    .type_references
                    .insert_fixed_array(updated_element, updated_length)
            }
            TypeReferenceNode::Slice { element_type } => {
                let updated_element = self.rewrite_type_reference(element_type);
                if updated_element == element_type {
                    return handle;
                }
                self.trees.type_references.insert_slice(updated_element)
            }
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } => {
                let (updated_lifetimes, lifetimes_changed) =
                    self.rewrite_lifetimes(&lifetime_arguments);
                let updated_arguments = self.rewrite_type_reference_span(arguments);
                if !lifetimes_changed && updated_arguments == arguments {
                    return handle;
                }
                self.trees
                    .type_references
                    .insert(TypeReferenceNode::Generic {
                        base_name,
                        lifetime_arguments: updated_lifetimes,
                        arguments: updated_arguments,
                    })
            }
            TypeReferenceNode::StaticSelection(selection) => {
                match self.rewrite_static_machine_argument(&selection) {
                    Some(updated) => self
                        .trees
                        .type_references
                        .insert(TypeReferenceNode::StaticSelection(Arc::new(updated))),
                    None => handle,
                }
            }
            TypeReferenceNode::ConstructorCarrier(selection) => {
                match self.rewrite_static_machine_argument(&selection) {
                    Some(updated) => self
                        .trees
                        .type_references
                        .insert(TypeReferenceNode::ConstructorCarrier(Arc::new(updated))),
                    None => handle,
                }
            }
            TypeReferenceNode::Callable { signature } => {
                let existing = self.trees.items.state_signature(signature).clone();
                match self.rewrite_state_signature(&existing) {
                    Some(updated) => {
                        let inserted = self.trees.items.insert_state_signature(&updated);
                        self.trees
                            .type_references
                            .insert(TypeReferenceNode::Callable {
                                signature: inserted,
                            })
                    }
                    None => handle,
                }
            }
            TypeReferenceNode::ConstExpression(expression) => {
                let updated = self.rewrite_expression(expression);
                if updated == expression {
                    return handle;
                }
                self.trees
                    .type_references
                    .insert(TypeReferenceNode::ConstExpression(updated))
            }
            TypeReferenceNode::SomeOpening(_) | TypeReferenceNode::Unit => handle,
        }
    }

    fn rewrite_type_reference_span(
        &mut self,
        span: HandleSpan<TypeReferenceHandle>,
    ) -> HandleSpan<TypeReferenceHandle> {
        if span.is_empty() || self.is_identity() {
            return span;
        }
        let existing = self
            .trees
            .type_references
            .type_reference_handles(span)
            .to_vec();
        let mut changed = false;
        let mut rewritten = Vec::with_capacity(existing.len());
        for handle in existing {
            let updated = self.rewrite_type_reference(handle);
            changed |= updated != handle;
            rewritten.push(updated);
        }
        if !changed {
            return span;
        }
        self.trees
            .type_references
            .insert_type_reference_handles(rewritten)
    }

    fn rewrite_constraint_span(
        &mut self,
        span: HandleSpan<DomainConstraint>,
    ) -> HandleSpan<DomainConstraint> {
        if span.is_empty() || self.is_identity() {
            return span;
        }
        let existing = self.trees.type_references.constraints(span).to_vec();
        let mut changed = false;
        let mut rewritten = Vec::with_capacity(existing.len());
        for constraint in existing {
            let updated_arguments = self.rewrite_type_reference_span(constraint.arguments);
            changed |= updated_arguments != constraint.arguments;
            rewritten.push(DomainConstraint {
                name: constraint.name,
                arguments: updated_arguments,
            });
        }
        if !changed {
            return span;
        }
        self.trees.type_references.insert_constraints(rewritten)
    }

    fn rewrite_static_machine_argument(
        &mut self,
        argument: &StaticMachineArgument,
    ) -> Option<StaticMachineArgument> {
        if self.is_identity() {
            return None;
        }
        if !argument.type_reference.is_valid()
            && argument.application.is_none()
            && argument.const_literal.is_none()
            && argument.evidence_projection.is_none()
            && let [name] = argument.path.as_ref()
            && let Some(replacement) = self.renamed_binder(name)
        {
            return Some(StaticMachineArgument {
                path: Arc::from([replacement]),
                ..Default::default()
            });
        }
        let updated_type = self.rewrite_type_reference(argument.type_reference);
        let mut changed = updated_type != argument.type_reference;
        let updated_application = match &argument.application {
            Some(application) => {
                let (lifetime_arguments, lifetimes_changed) =
                    self.rewrite_lifetimes(&application.lifetime_arguments);
                let mut args_changed = false;
                let arguments: Arc<[StaticMachineArgument]> = application
                    .arguments
                    .iter()
                    .map(
                        |nested| match self.rewrite_static_machine_argument(nested) {
                            Some(updated) => {
                                args_changed = true;
                                updated
                            }
                            None => nested.clone(),
                        },
                    )
                    .collect();
                let member = if application.member.is_valid() {
                    let existing_member = self
                        .trees
                        .expressions
                        .static_member(application.member)
                        .expect("qualified static member belongs to syntax table")
                        .clone();
                    match self.rewrite_static_machine_argument(&existing_member) {
                        Some(updated_member) => {
                            changed = true;
                            self.trees.expressions.insert_static_member(updated_member)
                        }
                        None => application.member,
                    }
                } else {
                    application.member
                };
                if lifetimes_changed || args_changed || member != application.member {
                    changed = true;
                    Some(Arc::new(StaticSymbolApplication {
                        member,
                        lifetime_arguments: lifetime_arguments.into(),
                        arguments,
                    }))
                } else {
                    Some(Arc::clone(application))
                }
            }
            None => None,
        };
        if !changed {
            return None;
        }
        let mut updated = argument.clone();
        updated.type_reference = updated_type;
        updated.application = updated_application;
        Some(updated)
    }

    fn rewrite_expression_list(
        &mut self,
        span: HandleSpan<ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        if span.is_empty() || self.is_identity() {
            return span;
        }
        let existing = self.trees.expressions.expression_handles(span).to_vec();
        let mut changed = false;
        let mut rewritten = Vec::with_capacity(existing.len());
        for handle in existing {
            let updated = self.rewrite_expression(handle);
            changed |= updated != handle;
            rewritten.push(updated);
        }
        if !changed {
            return span;
        }
        self.trees.expressions.insert_expression_handles(rewritten)
    }

    fn rewrite_match_fields(
        &mut self,
        span: HandleSpan<TableMatchField>,
    ) -> HandleSpan<TableMatchField> {
        if span.is_empty() || self.is_identity() {
            return span;
        }
        let existing = self.trees.expressions.match_fields(span).to_vec();
        let mut changed = false;
        let mut rewritten = Vec::with_capacity(existing.len());
        for field in existing {
            let action = match field.action {
                MatchFieldAction::Equal(value) => {
                    let updated = self.rewrite_expression(value);
                    changed |= updated != value;
                    MatchFieldAction::Equal(updated)
                }
                other @ MatchFieldAction::Bind(_) | other @ MatchFieldAction::Waive => other,
            };
            rewritten.push(TableMatchField { action, ..field });
        }
        if !changed {
            return span;
        }
        self.trees.expressions.insert_match_fields(rewritten)
    }

    fn rewrite_destructure_pattern(
        &mut self,
        pattern: TableDestructurePattern,
    ) -> (TableDestructurePattern, bool) {
        let head = self.rewrite_expression(pattern.head);
        let application_type = self.rewrite_type_reference(pattern.application_type);
        let fields = self.rewrite_match_fields(pattern.fields);
        let changed = head != pattern.head
            || application_type != pattern.application_type
            || fields != pattern.fields;
        (
            TableDestructurePattern {
                head,
                application_type,
                fields,
                ..pattern
            },
            changed,
        )
    }

    fn rewrite_expression(&mut self, handle: ExpressionHandle) -> ExpressionHandle {
        if !handle.is_valid() || self.is_identity() {
            return handle;
        }
        let node = self.trees.expressions.expression(handle).clone();
        let source_span = self.trees.expressions.source_span(handle);
        let updated_node = match node {
            ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::String(_) => return handle,
            ExpressionNode::Name {
                members,
                application,
            } => {
                let Some(path_application) = application else {
                    return handle;
                };
                let selection = StaticMachineArgument {
                    application: Some(path_application),
                    ..Default::default()
                };
                let Some(updated) = self.rewrite_static_machine_argument(&selection) else {
                    return handle;
                };
                ExpressionNode::Name {
                    members,
                    application: updated.application,
                }
            }
            ExpressionNode::ZeroValue(type_reference) => {
                let updated = self.rewrite_type_reference(type_reference);
                if updated == type_reference {
                    return handle;
                }
                ExpressionNode::ZeroValue(updated)
            }
            ExpressionNode::TypeExpression(type_reference) => {
                let updated = self.rewrite_type_reference(type_reference);
                if updated == type_reference {
                    return handle;
                }
                ExpressionNode::TypeExpression(updated)
            }
            ExpressionNode::Unary(unary) => {
                let operand = self.rewrite_expression(unary.operand);
                if operand == unary.operand {
                    return handle;
                }
                ExpressionNode::Unary(TableUnaryExpression {
                    operator: unary.operator,
                    operand,
                })
            }
            ExpressionNode::Binary(binary) => {
                let left = self.rewrite_expression(binary.left);
                let right = self.rewrite_expression(binary.right);
                if left == binary.left && right == binary.right {
                    return handle;
                }
                ExpressionNode::Binary(TableBinaryExpression {
                    left,
                    right,
                    ..binary
                })
            }
            ExpressionNode::ArrayLiteral(values) => {
                let updated = self.rewrite_expression_list(values);
                if updated == values {
                    return handle;
                }
                ExpressionNode::ArrayLiteral(updated)
            }
            ExpressionNode::Atomic(atomic) => {
                let value = self.rewrite_expression(atomic.value);
                let result = self.rewrite_expression(atomic.result);
                if value == atomic.value && result == atomic.result {
                    return handle;
                }
                ExpressionNode::Atomic(TableAtomicExpression {
                    value,
                    result,
                    ..atomic
                })
            }
            ExpressionNode::Indexed(indexed) => {
                let collection = self.rewrite_expression(indexed.collection);
                let index = self.rewrite_expression(indexed.index);
                if collection == indexed.collection && index == indexed.index {
                    return handle;
                }
                ExpressionNode::Indexed(TableIndexedExpression { collection, index })
            }
            ExpressionNode::Borrow(borrow) => {
                let target = self.rewrite_expression(borrow.target);
                if target == borrow.target {
                    return handle;
                }
                ExpressionNode::Borrow(TableBorrowExpression { target, ..borrow })
            }
            ExpressionNode::Range(range) => {
                let start = self.rewrite_expression(range.start);
                let end = self.rewrite_expression(range.end);
                if start == range.start && end == range.end {
                    return handle;
                }
                ExpressionNode::Range(TableRangeExpression {
                    start,
                    end,
                    ..range
                })
            }
            ExpressionNode::Member(member_handle) => {
                let member = self.trees.expressions.member(member_handle).clone();
                let receiver = self.rewrite_expression(member.receiver);
                if receiver == member.receiver {
                    return handle;
                }
                let inserted = self
                    .trees
                    .expressions
                    .insert_member(TableMemberExpression { receiver, ..member });
                ExpressionNode::Member(inserted)
            }
            ExpressionNode::Cast(cast_handle) => {
                let cast = *self.trees.expressions.cast(cast_handle);
                let value = self.rewrite_expression(cast.value);
                let target_type = self.rewrite_type_reference(cast.target_type);
                let semantic_domain_arguments =
                    self.rewrite_type_reference_span(cast.semantic_domain_arguments);
                if value == cast.value
                    && target_type == cast.target_type
                    && semantic_domain_arguments == cast.semantic_domain_arguments
                {
                    return handle;
                }
                let inserted = self.trees.expressions.insert_cast(TableCastExpression {
                    value,
                    target_type,
                    semantic_domain_arguments,
                    ..cast
                });
                ExpressionNode::Cast(inserted)
            }
            ExpressionNode::Membership(membership_handle) => {
                let membership = *self.trees.expressions.membership(membership_handle);
                let value = self.rewrite_expression(membership.value);
                let domain_arguments =
                    self.rewrite_type_reference_span(membership.domain_arguments);
                if value == membership.value && domain_arguments == membership.domain_arguments {
                    return handle;
                }
                let inserted =
                    self.trees
                        .expressions
                        .insert_membership(TableMembershipExpression {
                            value,
                            domain_arguments,
                            ..membership
                        });
                ExpressionNode::Membership(inserted)
            }
            ExpressionNode::Call(call) => {
                let callee = self.rewrite_expression(call.callee);
                let receiver = self.rewrite_expression(call.receiver);
                let mut machine_args_changed = false;
                let machine_arguments = if call.machine_arguments.is_empty() {
                    Arc::clone(&call.machine_arguments)
                } else {
                    call.machine_arguments
                        .iter()
                        .map(
                            |argument| match self.rewrite_static_machine_argument(argument) {
                                Some(updated) => {
                                    machine_args_changed = true;
                                    updated
                                }
                                None => argument.clone(),
                            },
                        )
                        .collect()
                };
                let arguments = self.rewrite_expression_list(call.arguments);
                if callee == call.callee
                    && receiver == call.receiver
                    && !machine_args_changed
                    && arguments == call.arguments
                {
                    return handle;
                }
                ExpressionNode::Call(CallRow::new(TableCallExpression {
                    callee,
                    receiver,
                    machine_arguments,
                    arguments,
                    ..(*call).clone()
                }))
            }
            ExpressionNode::RequirementBinding(binding) => {
                let machine = self.rewrite_expression(binding.machine);
                let trait_arguments = self.rewrite_type_reference_span(binding.trait_arguments);
                if machine == binding.machine && trait_arguments == binding.trait_arguments {
                    return handle;
                }
                ExpressionNode::RequirementBinding(Arc::new(TableRequirementBinding {
                    machine,
                    trait_arguments,
                    ..(*binding).clone()
                }))
            }
            ExpressionNode::StructLiteral(literal_handle) => {
                let literal = self
                    .trees
                    .expressions
                    .struct_literal(literal_handle)
                    .clone();
                let application_type = self.rewrite_type_reference(literal.application_type);
                let existing_fields = self
                    .trees
                    .expressions
                    .struct_fields(literal.fields)
                    .to_vec();
                let mut fields_changed = false;
                let mut updated_fields = Vec::with_capacity(existing_fields.len());
                for field in existing_fields {
                    let value = self.rewrite_expression(field.value);
                    fields_changed |= value != field.value;
                    updated_fields.push(TableStructLiteralField { value, ..field });
                }
                if application_type == literal.application_type && !fields_changed {
                    return handle;
                }
                let fields = if fields_changed {
                    self.trees.expressions.insert_struct_fields(updated_fields)
                } else {
                    literal.fields
                };
                let inserted = self
                    .trees
                    .expressions
                    .insert_struct_literal(TableStructLiteral {
                        application_type,
                        fields,
                        ..literal
                    });
                ExpressionNode::StructLiteral(inserted)
            }
            ExpressionNode::SavedSubject(saved) => {
                let capture = self
                    .match_subject_renames
                    .iter()
                    .rev()
                    .find_map(|&(original, replacement)| {
                        (original == saved.capture).then_some(replacement)
                    })
                    .unwrap_or(saved.capture);
                let pattern_head = self.rewrite_expression(saved.pattern_head);
                if capture == saved.capture && pattern_head == saved.pattern_head {
                    return handle;
                }
                ExpressionNode::SavedSubject(TableSavedSubject {
                    component: saved.component,
                    capture,
                    pattern_head,
                })
            }
            ExpressionNode::Match(dispatch) => {
                let saved_subject_mark = self.match_subject_renames.len();
                let existing_captures = self.trees.expressions.match_captures(dispatch).to_vec();
                let mut captures_changed = false;
                let mut updated_captures = Vec::with_capacity(existing_captures.len());
                for capture in existing_captures {
                    let subject = self.trees.expressions.match_subject(capture).subject;
                    let updated_subject = self.rewrite_expression(subject);
                    if updated_subject != subject {
                        captures_changed = true;
                        let replacement =
                            self.trees.expressions.insert_match_subject(updated_subject);
                        self.match_subject_renames.push((capture, replacement));
                        updated_captures.push(replacement);
                    } else {
                        updated_captures.push(capture);
                    }
                }
                let existing_arms = self.trees.expressions.match_arms(dispatch.arms).to_vec();
                let mut arms_changed = false;
                let mut updated_arms = Vec::with_capacity(existing_arms.len());
                for arm in existing_arms {
                    let existing_patterns =
                        self.trees.expressions.match_patterns(arm.patterns).to_vec();
                    let mut patterns_changed = false;
                    let mut updated_patterns = Vec::with_capacity(existing_patterns.len());
                    for pattern in existing_patterns {
                        let updated_pattern = match pattern {
                            MatchPattern::Value(value) => {
                                let updated = self.rewrite_expression(value);
                                patterns_changed |= updated != value;
                                MatchPattern::Value(updated)
                            }
                            MatchPattern::Destructure(destructure) => {
                                let (updated, did_change) =
                                    self.rewrite_destructure_pattern(destructure);
                                patterns_changed |= did_change;
                                MatchPattern::Destructure(updated)
                            }
                            MatchPattern::Wildcard => MatchPattern::Wildcard,
                        };
                        updated_patterns.push(updated_pattern);
                    }
                    let patterns = if patterns_changed {
                        self.trees
                            .expressions
                            .insert_match_patterns(updated_patterns)
                    } else {
                        arm.patterns
                    };
                    let guard = self.rewrite_expression(arm.guard);
                    let value = self.rewrite_expression(arm.value);
                    arms_changed |=
                        patterns != arm.patterns || guard != arm.guard || value != arm.value;
                    updated_arms.push(TableMatchArm {
                        patterns,
                        guard,
                        value,
                        source_span: arm.source_span,
                    });
                }
                self.match_subject_renames.truncate(saved_subject_mark);
                if !captures_changed && !arms_changed {
                    return handle;
                }
                let subjects = if captures_changed {
                    self.trees
                        .expressions
                        .insert_match_captures(updated_captures)
                } else {
                    dispatch.subjects
                };
                let arms = if arms_changed {
                    self.trees.expressions.insert_match_arms(updated_arms)
                } else {
                    dispatch.arms
                };
                ExpressionNode::Match(TableMatchExpression { subjects, arms })
            }
            ExpressionNode::Block(block) => {
                let existing_statements = self
                    .trees
                    .statements
                    .block_statements(block.statements)
                    .to_vec();
                let mut statements_changed = false;
                let mut updated_statements = Vec::with_capacity(existing_statements.len());
                for statement in existing_statements {
                    let updated = self.rewrite_block_statement(statement);
                    statements_changed |= updated != statement;
                    updated_statements.push(updated);
                }
                let tail = self.rewrite_expression(block.tail);
                if !statements_changed && tail == block.tail {
                    return handle;
                }
                let statements = if statements_changed {
                    self.trees
                        .statements
                        .insert_block_statements(updated_statements)
                } else {
                    block.statements
                };
                ExpressionNode::Block(TableBlockExpression { statements, tail })
            }
        };
        self.trees
            .expressions
            .insert_spanned(updated_node, source_span)
    }

    fn rewrite_transition_target(
        &mut self,
        handle: TransitionTargetHandle,
    ) -> TransitionTargetHandle {
        if !handle.is_valid() {
            return handle;
        }
        let target = self.trees.statements.transition_target(handle).clone();
        match target {
            TransitionTargetNode::Named(call) => {
                let updated = self.rewrite_expression(call);
                if updated == call {
                    handle
                } else {
                    self.trees
                        .statements
                        .insert_transition_target(TransitionTargetNode::Named(updated))
                }
            }
            TransitionTargetNode::Value(value) => {
                let updated = self.rewrite_expression(value);
                if updated == value {
                    handle
                } else {
                    self.trees
                        .statements
                        .insert_transition_target(TransitionTargetNode::Value(updated))
                }
            }
            TransitionTargetNode::Terminal => handle,
        }
    }

    fn rewrite_block_statement(&mut self, handle: StatementHandle) -> StatementHandle {
        let statement = *self.trees.statements.statement(handle);
        let updated_statement = match statement {
            StatementNode::Assignment(assignment) => {
                let target = self.rewrite_expression(assignment.target);
                let value = self.rewrite_expression(assignment.value);
                if target == assignment.target && value == assignment.value {
                    return handle;
                }
                StatementNode::Assignment(TableAssignment { target, value })
            }
            StatementNode::Call(call) => {
                let expression = self.rewrite_expression(call.expression);
                if expression == call.expression {
                    return handle;
                }
                StatementNode::Call(TableCall {
                    expression,
                    discards_result: call.discards_result,
                })
            }
            StatementNode::Expression(value) => {
                let updated = self.rewrite_expression(value);
                if updated == value {
                    return handle;
                }
                StatementNode::Expression(updated)
            }
            StatementNode::LocalData(local_handle) => {
                let local_data = self.trees.statements.local_data(local_handle).clone();
                let type_reference = self.rewrite_type_reference(local_data.type_reference);
                let initial_value = self.rewrite_expression(local_data.initial_value);
                let pattern_fields = self.rewrite_match_fields(local_data.pattern_fields);
                if type_reference == local_data.type_reference
                    && initial_value == local_data.initial_value
                    && pattern_fields == local_data.pattern_fields
                {
                    return handle;
                }
                StatementNode::LocalData(self.trees.statements.insert_local_data(TableLocalData {
                    type_reference,
                    initial_value,
                    pattern_fields,
                    ..local_data
                }))
            }
            StatementNode::Transition(transition_handle) => {
                let transition = *self.trees.statements.transition(transition_handle);
                let existing_patterns = self
                    .trees
                    .statements
                    .transition_patterns(transition.patterns)
                    .to_vec();
                let mut patterns_changed = false;
                let mut updated_patterns = Vec::with_capacity(existing_patterns.len());
                for pattern in existing_patterns {
                    let subject = self.rewrite_expression(pattern.subject);
                    let (destructure, did_change) =
                        self.rewrite_destructure_pattern(pattern.pattern);
                    patterns_changed |= subject != pattern.subject || did_change;
                    updated_patterns.push(TransitionPattern {
                        subject,
                        pattern: destructure,
                        ..pattern
                    });
                }
                let target = self.rewrite_transition_target(transition.target);
                let continuation = self.rewrite_transition_target(transition.continuation);
                let (guard, guard_changed) = match transition.guard {
                    TransitionGuardNode::Always => (TransitionGuardNode::Always, false),
                    TransitionGuardNode::When(expression) => {
                        let updated = self.rewrite_expression(expression);
                        (TransitionGuardNode::When(updated), updated != expression)
                    }
                };
                if !patterns_changed
                    && target == transition.target
                    && continuation == transition.continuation
                    && !guard_changed
                {
                    return handle;
                }
                let patterns = if patterns_changed {
                    self.trees
                        .statements
                        .insert_transition_patterns(updated_patterns)
                } else {
                    transition.patterns
                };
                StatementNode::Transition(self.trees.statements.insert_transition(
                    TableTransition {
                        patterns,
                        target,
                        continuation,
                        guard,
                        ..transition
                    },
                ))
            }
            StatementNode::AssemblyFact(fact) => {
                let expression = self.rewrite_expression(fact.expression);
                if expression == fact.expression {
                    return handle;
                }
                StatementNode::AssemblyFact(TableAssemblyFact {
                    kind: fact.kind,
                    expression,
                })
            }
            StatementNode::RootBinding(binding_handle) => {
                let binding = self.trees.statements.root_binding(binding_handle).clone();
                let receiver = self.rewrite_expression(binding.receiver);
                let implementation_operand =
                    self.rewrite_expression(binding.implementation_operand);
                if receiver == binding.receiver
                    && implementation_operand == binding.implementation_operand
                {
                    return handle;
                }
                StatementNode::RootBinding(self.trees.statements.insert_root_binding(RootBinding {
                    receiver,
                    implementation_operand,
                    ..binding
                }))
            }
            StatementNode::ProofOutputBindingStatement(binding) => {
                let call = self.rewrite_expression(binding.call);
                if call == binding.call {
                    return handle;
                }
                StatementNode::ProofOutputBindingStatement(TableProofOutputBindingStatement {
                    bindings: binding.bindings,
                    call,
                })
            }
            StatementNode::Assembly(_)
            | StatementNode::AuthoredAssembly(_)
            | StatementNode::Dispatch(_) => {
                debug_assert!(
                    false,
                    "assembly and dispatch statements cannot appear inside a data header expression"
                );
                return handle;
            }
        };
        self.trees.statements.insert(updated_statement)
    }
}
