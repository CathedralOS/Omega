/*
    Declaration-scoped facts bind lexical subjects before selecting remaining
    closed type names. Complete source-visible paths retain semantic namespace
    ancestry, including declarations physically stored at root, so authored
    selection custody survives generic equation discharge.
*/
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::{JoinedPath, SymbolTable};
use crate::tables::resolved_declarations;
use semantic_vocabulary::byte_predicates::ByteSequencePredicate;
use symbols::{SymbolHandle, SymbolKind};

use crate::declaration_selection::CollectionMeasure;
use crate::names::expressions::assign_membership_symbol;
use crate::names::expressions::assign_struct_literal_symbols;
use crate::names::lookup::MembershipSelection;
use crate::names::lookup::diagnostic_path_source_span;
use crate::names::lookup::membership_selection;
use crate::names::targets::resolve_free_call_target_symbol;
use crate::names::type_references::{
    assign_type_reference_argument_symbols_with_constraints, bind_named_slot_arguments,
    resolve_value_in_type_symbol,
};
use crate::source_resolved::data::DataDefinition;
use crate::source_resolved::data::DataMember;
use crate::source_resolved::data::TypeParameter;
use crate::source_resolved::data::TypeParameterKind;
use crate::source_resolved::domain::ProofFact;
use crate::source_resolved::expression::BinaryOperator;
use crate::source_resolved::expression::ExpressionHandle;
use crate::source_resolved::expression::ExpressionNode;
use crate::source_resolved::expression::ExpressionTable;
use crate::source_resolved::expression::TableNamePath;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::DomainConstraint;
use std::iter::once;

mod case_members {
    /*
        Guarded payload names retain the selected declaration, not proof of access.
        Specification formation independently checks the preceding conjunct and its
        exact receiver before admitting a payload projection.
    */

    use crate::source_resolved::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
    use crate::source_resolved::name::DiagnosticName;
    use symbols::{SymbolHandle, SymbolKind};

    use super::ProofExpressionContext;

    pub(in crate::names) struct CaseSelection {
        subject: ExpressionHandle,
        variant: SymbolHandle,
    }

    impl ProofExpressionContext<'_> {
        pub(in crate::names) fn collect_case_selections(&mut self, expression: ExpressionHandle) {
            let next = match self.expression_table.expression(expression) {
                ExpressionNode::Membership(membership) if membership.case_symbol.is_valid() => {
                    self.case_selections.push(CaseSelection {
                        subject: membership.value,
                        variant: membership.case_symbol,
                    });
                    None
                }
                ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And => {
                    Some((binary.left, binary.right))
                }
                _ => None,
            };
            if let Some((left, right)) = next {
                self.collect_case_selections(left);
                self.collect_case_selections(right);
            }
        }

        pub(in crate::names) fn assign_guarded_case_member(
            &mut self,
            expression: ExpressionHandle,
        ) {
            if self.case_selections.is_empty() {
                return;
            }
            let ExpressionNode::Member(member) = self.expression_table.expression(expression)
            else {
                return;
            };
            if member.member_symbol.is_valid() || member.case_variant.is_some() {
                return;
            }
            let mut selections = self
                .case_selections
                .iter()
                .filter(|selection| self.same_case_subject(selection.subject, member.receiver));
            let Some(selection) = selections.next() else {
                return;
            };
            let variant = selection.variant;
            if selections.any(|other| other.variant != variant) {
                return;
            }
            let Some(children) = self.symbols.child_handles(variant) else {
                return;
            };
            let mut fields = children.filter(|symbol| {
                self.symbols.get(*symbol).kind == SymbolKind::Field
                    && self.symbols.name(*symbol) == member.member.as_str()
            });
            let Some(field) = fields.next() else {
                return;
            };
            if fields.next().is_some() {
                return;
            }
            let case_name = DiagnosticName::generated(self.symbols.name(variant));
            if let ExpressionNode::Member(member) = self.expression_table.expression_mut(expression)
            {
                member.member_symbol = field;
                member.case_variant = Some(Box::new(case_name));
            }
        }

        /*
            Only exact resolved storage paths share a selection. Equal spellings or
            independently evaluated calls do not identify the same subject.
        */
        fn same_case_subject(&self, left: ExpressionHandle, right: ExpressionHandle) -> bool {
            match (
                self.expression_table.expression(left),
                self.expression_table.expression(right),
            ) {
                (ExpressionNode::Name(left), ExpressionNode::Name(right)) => {
                    let left_members = self
                        .expression_table
                        .name_path_member_symbols(left.member_symbols);
                    let right_members = self
                        .expression_table
                        .name_path_member_symbols(right.member_symbols);
                    left.head_symbol.is_valid()
                        && left.symbol.is_valid()
                        && left.head_symbol == right.head_symbol
                        && left.symbol == right.symbol
                        && left_members.len() == left.members.count() as usize
                        && right_members.len() == right.members.count() as usize
                        && left_members.iter().all(|symbol| symbol.is_valid())
                        && left_members == right_members
                }
                (ExpressionNode::Member(left), ExpressionNode::Member(right)) => {
                    left.member_symbol.is_valid()
                        && left.member_symbol == right.member_symbol
                        && self.same_case_subject(left.receiver, right.receiver)
                }
                _ => false,
            }
        }
    }
}

pub(in crate::names) fn assign_domain_fact_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    roots_start: crate::lowering::lowerer::RootWatermarks,
    storage_start: crate::lowering::lowerer::StorageWatermarks,
) {
    if roots_start.domain_definitions >= program.roots.domain_definitions.len()
        && storage_start.signature_contracts
            >= program.tables.declarations.signature_contracts.len()
        && roots_start.data_definitions >= program.roots.data_definitions.len()
        && roots_start.traits >= program.roots.traits.len()
    {
        return;
    }
    let domain_path_members = &program.tables.declarations.domain_path_members;
    for index in roots_start.domain_definitions..program.roots.domain_definitions.len() {
        let domain = &mut program.roots.domain_definitions[index];
        let Some(alias) = domain.alias.as_mut() else {
            continue;
        };
        for constituent in &mut alias.constituents {
            let members = domain_path_members.span_or_empty(constituent.domain);
            let name = members.joined_path();
            constituent.domain_symbol =
                resolve_domain_symbol(symbols, &name, diagnostic_path_source_span(members));
        }
    }
    let mut proof_fact_scopes = program
        .domain_definitions
        .iter()
        .skip(roots_start.domain_definitions)
        .filter(|domain| !domain.facts.is_empty())
        .map(|domain| {
            let local_symbols = resolved_declarations(program)
                .data_type_parameters
                .span_or_empty(domain.type_parameters)
                .iter()
                .map(|parameter| (parameter.name.as_str().to_owned(), parameter.symbol))
                .chain(once((
                    domain.subject_name.as_str().to_owned(),
                    domain.subject_symbol,
                )))
                .collect();
            (
                domain.facts,
                local_symbols,
                Some(domain.type_parameters),
                false,
            )
        })
        .collect::<Vec<_>>();
    proof_fact_scopes.extend(
        resolved_declarations(program)
            .signature_contracts
            .iter()
            .skip(storage_start.signature_contracts)
            .filter(|(_, contract)| !contract.facts.is_empty())
            .map(|(_, contract)| (contract.facts, Vec::new(), None, false)),
    );
    proof_fact_scopes.extend(
        program
            .data_definitions
            .iter()
            .skip(roots_start.data_definitions)
            .flat_map(|definition| {
                let members = resolved_declarations(program)
                    .data_members
                    .span_or_empty(definition.members);
                let has_variant_facts = members.iter().any(|member| {
            matches!(member, DataMember::Variant(variant) if !variant.requires_facts.is_empty())
        });
                if definition.requires_facts.is_empty() && !has_variant_facts {
                    return Vec::new();
                }
                let params = resolved_declarations(program)
                    .data_type_parameters
                    .span_or_empty(definition.type_parameters);
                let descriptor_parameters = if params
                    .iter()
                    .any(|parameter| matches!(parameter.kind, TypeParameterKind::Value { .. }))
                {
                    params
                        .iter()
                        .filter(|parameter| {
                            matches!(parameter.kind, TypeParameterKind::Value { .. })
                        })
                        .zip(members)
                        .filter_map(|(parameter, member)| match member {
                            DataMember::Field(field) if field.name == parameter.name => {
                                Some(parameter.symbol)
                            }
                            _ => None,
                        })
                        .collect::<Vec<_>>()
                } else {
                    Vec::new()
                };
                let mut local_symbols = params
                    .iter()
                    .filter(|parameter| {
                        descriptor_parameters.is_empty()
                            || !descriptor_parameters.contains(&parameter.symbol)
                    })
                    .map(|parameter| (parameter.name.as_str().to_owned(), parameter.symbol))
                    .collect::<Vec<_>>();
                local_symbols.extend(members.iter().filter_map(|member| match member {
                    DataMember::Field(field) => {
                        Some((field.name.as_str().to_owned(), field.symbol))
                    }
                    DataMember::Variant(_) => None,
                }));
                if definition.predicate_subject_symbol.is_valid() {
                    local_symbols.push(("self".to_owned(), definition.predicate_subject_symbol));
                }
                let mut scopes = Vec::new();
                if !definition.requires_facts.is_empty() {
                    scopes.push((
                        definition.requires_facts,
                        if has_variant_facts {
                            local_symbols.clone()
                        } else {
                            std::mem::take(&mut local_symbols)
                        },
                        Some(definition.type_parameters),
                        true,
                    ));
                }
                if has_variant_facts {
                    for member in members {
                        if let DataMember::Variant(variant) = member
                            && !variant.requires_facts.is_empty()
                        {
                            let payload_fields = resolved_declarations(program)
                                .data_payload_fields
                                .span_or_empty(variant.payload);
                            let mut scope =
                                Vec::with_capacity(payload_fields.len() + local_symbols.len());
                            scope.extend(
                                payload_fields
                                    .iter()
                                    .map(|field| (field.name.as_str().to_owned(), field.symbol)),
                            );
                            let payload_count = scope.len();
                            for (name, symbol) in &local_symbols {
                                if !scope[..payload_count]
                                    .iter()
                                    .any(|(payload_name, _)| payload_name == name)
                                {
                                    scope.push((name.clone(), *symbol));
                                }
                            }
                            scopes.push((
                                variant.requires_facts,
                                scope,
                                Some(definition.type_parameters),
                                true,
                            ));
                        }
                    }
                }
                scopes
            }),
    );
    proof_fact_scopes.extend(
        program
            .roots
            .traits
            .iter()
            .skip(roots_start.traits)
            .filter_map(|definition| {
                if definition.requires_facts.is_empty() {
                    return None;
                }
                let mut local_symbols = resolved_declarations(program)
                    .data_type_parameters
                    .span_or_empty(definition.type_parameters)
                    .iter()
                    .map(|parameter| (parameter.name.as_str().to_owned(), parameter.symbol))
                    .collect::<Vec<_>>();
                local_symbols.extend(
                    resolved_declarations(program)
                        .trait_fields
                        .span_or_empty(definition.fields)
                        .iter()
                        .map(|field| (field.name.as_str().to_owned(), field.symbol)),
                );
                local_symbols.extend(
                    resolved_declarations(program)
                        .trait_machine_signatures
                        .span_or_empty(definition.machines)
                        .iter()
                        .map(|machine| (machine.name.as_str().to_owned(), machine.symbol)),
                );
                if definition.predicate_subject_symbol.is_valid() {
                    local_symbols.push(("self".to_owned(), definition.predicate_subject_symbol));
                }
                Some((
                    definition.requires_facts,
                    local_symbols,
                    Some(definition.type_parameters),
                    true,
                ))
            }),
    );
    let domain_path_members = &program.tables.declarations.domain_path_members;
    let data_type_parameters = &program.tables.declarations.data_type_parameters;
    let child_type_references = &mut program.tables.declarations.child_type_references;
    let type_constraints = &program.tables.types.constraints;
    let proof_facts = &mut program.tables.declarations.proof_facts;

    for (facts, local_symbols, type_parameters, logical_data_subject) in proof_fact_scopes {
        let local_type_parameters =
            type_parameters.map(|parameters| data_type_parameters.span_or_empty(parameters));
        for fact in proof_facts.span_mut_or_empty(facts) {
            match fact {
                ProofFact::Membership(membership) => {
                    assign_proof_expression_symbols(
                        symbols,
                        child_type_references,
                        type_constraints,
                        local_type_parameters,
                        &local_symbols,
                        logical_data_subject,
                        &mut program.tables.bodies.expressions,
                        membership.value,
                    );
                    let members = domain_path_members.span_or_empty(membership.domain);
                    let name = members.joined_path();
                    membership.domain_symbol = proof_fact_membership_domain(
                        symbols,
                        &name,
                        diagnostic_path_source_span(members),
                    );
                    if let Some(locals) = local_type_parameters
                        && !membership.domain_arguments.is_empty()
                    {
                        assign_type_reference_argument_symbols_with_constraints(
                            symbols,
                            child_type_references,
                            type_constraints,
                            locals,
                            membership.domain_arguments,
                        );
                        // The selected family gives each argument its role.
                        // Its const indices name values in the declaration
                        // that wrote this fact, including a refinement header.
                        if let Some(family) = program
                            .roots
                            .domain_definitions
                            .iter()
                            .find(|domain| domain.symbol == membership.domain_symbol)
                        {
                            let binders =
                                data_type_parameters.span_or_empty(family.type_parameters);
                            bind_named_slot_arguments(
                                symbols,
                                SymbolHandle::invalid(),
                                locals,
                                family.index_binders(binders),
                                child_type_references,
                                membership.domain_arguments,
                                |name| {
                                    name.is_source_backed().then(|| {
                                        resolve_value_in_type_symbol(symbols, locals, name)
                                    })
                                },
                            );
                        }
                    }
                    if child_type_references
                        .receiving_applications
                        .is_valid(membership.receiving_application)
                    {
                        let retained_name = child_type_references
                            .receiving_applications
                            .get(membership.receiving_application)
                            .name
                            .clone();
                        crate::constants::bind_receiving_application(
                            child_type_references,
                            membership.receiving_application,
                            &retained_name,
                            membership.domain_symbol,
                            membership.domain_arguments,
                        );
                    }
                }
                ProofFact::Expression(expression) => {
                    assign_proof_expression_symbols(
                        symbols,
                        child_type_references,
                        type_constraints,
                        local_type_parameters,
                        &local_symbols,
                        logical_data_subject,
                        &mut program.tables.bodies.expressions,
                        *expression,
                    );
                }
            }
        }
    }

    update_data_zero_gates(program, symbols);
}

/*
    Resolve the conservative declaration gate after lexical subjects and domains
    are bound. Only stored fields are born zero; static binders remain unknown
    until typed application preparation retains their actual arguments.
*/
fn update_data_zero_gates(program: &mut SymbolResolvedTrees, symbols: &SymbolTable) {
    let domain_definitions = &program.roots.domain_definitions;
    let proof_facts = &program.tables.declarations.proof_facts;
    let data_members = &program.tables.declarations.data_members;
    let expressions = &program.tables.bodies.expressions;

    program.roots.data_definitions.for_each_mut(|definition| {
        let first_variant_gates_zero = data_members
            .span_or_empty(definition.members)
            .iter()
            .find_map(|member| match member {
                DataMember::Variant(variant) => Some(variant),
                DataMember::Field(_) => None,
            })
            .is_some_and(|variant| {
                proof_facts
                    .span_or_empty(variant.requires_facts)
                    .iter()
                    .any(|fact| match fact {
                        ProofFact::Expression(expression) => {
                            fact_expression_is_constant_false(expressions, *expression)
                        }
                        ProofFact::Membership(_) => false,
                    })
            });
        if first_variant_gates_zero {
            definition.zero_gated = true;
            return;
        }
        let facts = proof_facts.span_or_empty(definition.requires_facts);
        if facts.is_empty() {
            definition.zero_gated = false;
            return;
        }
        let expressions_gate_zero = facts
            .iter()
            .filter_map(|fact| match fact {
                ProofFact::Expression(expression) => Some(*expression),
                ProofFact::Membership(_) => None,
            })
            .any(|expression| {
                zero_fold(expressions, data_members, definition, expression)
                    .is_none_or(|value| value == 0)
            });
        if expressions_gate_zero {
            definition.zero_gated = true;
            return;
        }
        let mut saw_membership = false;
        let mut memberships_admit_zero = true;
        for fact in facts {
            let ProofFact::Membership(membership) = fact else {
                continue;
            };
            saw_membership = true;
            memberships_admit_zero &= resolved_domain_byte_predicate(
                symbols,
                domain_definitions,
                proof_facts,
                expressions,
                membership.domain_symbol,
            )
            .is_some_and(|predicate| predicate.holds_for(&[]));
            if !memberships_admit_zero {
                break;
            }
        }
        definition.zero_gated = saw_membership && !memberships_admit_zero;
    });
}

fn zero_fold(
    expressions: &ExpressionTable,
    data_members: &arena::RetainedArena<DataMember>,
    definition: &DataDefinition,
    expression: ExpressionHandle,
) -> Option<i128> {
    use crate::source_resolved::expression::{BinaryOperator, ExpressionNode};
    match expressions.expression(expression) {
        ExpressionNode::Name(path) => data_members
            .span_or_empty(definition.members)
            .iter()
            .any(|member| {
                matches!(member, DataMember::Field(field)
                if path.symbol.is_valid() && field.symbol == path.symbol)
            })
            .then_some(0),
        ExpressionNode::Member(member)
            if CollectionMeasure::from_authored_spelling(member.member.as_str()).is_some() =>
        {
            (zero_fold(expressions, data_members, definition, member.receiver)? == 0).then_some(0)
        }
        ExpressionNode::Integer(literal) => literal.decimal_value_i128(),
        ExpressionNode::Binary(binary) => {
            let left = zero_fold(expressions, data_members, definition, binary.left)?;
            let right = zero_fold(expressions, data_members, definition, binary.right)?;
            match binary.operator {
                BinaryOperator::Add => left.checked_add(right),
                BinaryOperator::Subtract => left.checked_sub(right),
                BinaryOperator::Multiply => left.checked_mul(right),
                BinaryOperator::LessOrEqual => Some(i128::from(left <= right)),
                BinaryOperator::Less => Some(i128::from(left < right)),
                BinaryOperator::GreaterOrEqual => Some(i128::from(left >= right)),
                BinaryOperator::Greater => Some(i128::from(left > right)),
                BinaryOperator::Equal => Some(i128::from(left == right)),
                BinaryOperator::NotEqual => Some(i128::from(left != right)),
                BinaryOperator::And => Some(i128::from(left != 0 && right != 0)),
                BinaryOperator::Or => Some(i128::from(left != 0 || right != 0)),
                _ => None,
            }
        }
        _ => None,
    }
}

/*
    A proof-fact expression that is a literal FALSE constant: the `0` witness
    synthesis leaves on an instance case whose `T == name` refuted, or an
    authored `where false` / `where 0`. Anything requiring evaluation is not
    counted -- an unprovable fact is not a contradiction.
*/
fn fact_expression_is_constant_false(
    expressions: &ExpressionTable,
    expression: ExpressionHandle,
) -> bool {
    match expressions.expression(expression) {
        ExpressionNode::Integer(literal) => literal.decimal_value_i128() == Some(0),
        ExpressionNode::Boolean(value) => !*value,
        _ => false,
    }
}

fn resolved_domain_byte_predicate(
    symbols: &SymbolTable,
    domain_definitions: &arena::OrderedRootArena<crate::source_resolved::domain::DomainDefinition>,
    proof_facts: &arena::RetainedArena<ProofFact>,
    expressions: &ExpressionTable,
    domain_symbol: SymbolHandle,
) -> Option<ByteSequencePredicate> {
    let domain = domain_definitions
        .iter()
        .find(|domain| domain.symbol == domain_symbol)?;
    let [ProofFact::Expression(expression)] = proof_facts.span_or_empty(domain.facts) else {
        return None;
    };
    let ExpressionNode::Call(call) = expressions.expression(*expression) else {
        return None;
    };
    if !call.target_symbol.is_valid()
        || !call.machine_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
    {
        return None;
    }
    let target = if symbols.get(call.target_symbol).kind == symbols::SymbolKind::State {
        symbols.get(call.target_symbol).parent
    } else {
        call.target_symbol
    };
    let Some(language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
        language_core::sealed_intrinsics::CompilerPrimitive::ByteObservation(predicate),
    )) = symbols.sealed_declaration(target, symbols.name(target))
    else {
        return None;
    };
    let [argument] = expressions.expression_handles(call.arguments) else {
        return None;
    };
    let mut argument = *argument;
    if !matches!(expressions.expression(argument), ExpressionNode::Borrow(_)) {
        return None;
    }
    if let ExpressionNode::Borrow(borrow) = expressions.expression(argument) {
        if borrow.access != language_core::ReferenceAccess::Shared {
            return None;
        }
        argument = borrow.target;
        if let ExpressionNode::Indexed(indexed) = expressions.expression(argument)
            && let ExpressionNode::Range(range) = expressions.expression(indexed.index)
        {
            if range.start.is_valid() || range.end.is_valid() || range.end_inclusive {
                return None;
            }
            argument = indexed.collection;
        }
    }
    let ExpressionNode::Name(path) = expressions.expression(argument) else {
        return None;
    };
    let members = expressions.name_path_members(path.members);
    matches!(members, [member] if member.is_self_receiver()).then_some(predicate)
}

/*
    One proof-surface expression walk: declaration predicates (membership
    values and `requires` facts) carry their declaration's generic scope and
    its lexical subjects through every child visit. Domain spellings are
    read from the membership lookup at the node, not from a second roster.
*/
struct ProofExpressionContext<'visit> {
    symbols: &'visit SymbolTable,
    child_type_references: &'visit mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &'visit arena::RetainedArena<DomainConstraint>,
    local_type_parameters: Option<&'visit [TypeParameter]>,
    local_symbols: &'visit [(String, SymbolHandle)],
    logical_data_subject: bool,
    expression_table: &'visit mut ExpressionTable,
    case_selections: Vec<case_members::CaseSelection>,
}

fn assign_proof_expression_symbols(
    symbols: &SymbolTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &arena::RetainedArena<DomainConstraint>,
    local_type_parameters: Option<&[TypeParameter]>,
    local_symbols: &[(String, SymbolHandle)],
    logical_data_subject: bool,
    expression_table: &mut ExpressionTable,
    expression: ExpressionHandle,
) {
    ProofExpressionContext {
        symbols,
        child_type_references,
        type_constraints,
        local_type_parameters,
        local_symbols,
        logical_data_subject,
        expression_table,
        case_selections: Vec::new(),
    }
    .assign(expression);
}

impl ProofExpressionContext<'_> {
    /// Declaration facts own static operands just as callable expressions do.
    /// The shared resolver owns type/static binders and source visibility;
    /// remaining value subjects use this declaration's exact lexical roster.
    fn assign_static_argument(
        &mut self,
        argument: &mut crate::source_resolved::expression::StaticMachineArgument,
    ) {
        if argument.type_reference.is_valid() {
            let mut reference = std::mem::replace(
                self.child_type_references.get_mut(argument.type_reference),
                crate::source_resolved::types::TypeReference::Unit,
            );
            crate::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
                self.symbols,
                self.child_type_references,
                self.type_constraints,
                self.local_type_parameters.unwrap_or(&[]),
                &mut reference,
            );
            *self.child_type_references.get_mut(argument.type_reference) = reference;
            argument.symbol = SymbolHandle::invalid();
        } else if !argument.symbol.is_valid()
            && argument.const_literal.is_none()
            && argument.evidence_projection.is_none()
        {
            crate::names::targets::assign_static_argument_symbol(
                self.symbols,
                SymbolHandle::invalid(),
                self.local_type_parameters.unwrap_or(&[]),
                argument,
                true,
            );
            let lexical = if !argument.symbol.is_valid()
                && let [name] = argument.path.as_ref()
            {
                let mut matching = self
                    .local_symbols
                    .iter()
                    .filter(|(candidate, _)| candidate == name.as_str());
                match (matching.next(), matching.next()) {
                    (None, _) => None,
                    (Some((_, symbol)), None) => Some(*symbol),
                    (Some(_), Some(_)) => Some(SymbolHandle::invalid()),
                }
            } else {
                None
            };
            if let Some(symbol) = lexical {
                argument.symbol = symbol;
            }
        }
        if let Some(application) = &mut argument.application {
            for nested in &mut application.arguments {
                self.assign_static_argument(nested);
            }
        }
    }
    /// Bind the fact's lexical subject: the single local or fact-parameter
    /// whose spelling matches the path's leaf. Several candidates stay
    /// unresolved rather than exposing an outer declaration, and an
    /// already-bound path is left alone.
    fn assign_lexical_subject(
        &mut self,
        members: arena::HandleSpan<DiagnosticName>,
        member_symbols: arena::HandleSpan<SymbolHandle>,
        expression: ExpressionHandle,
    ) -> bool {
        let Some(name) = self.expression_table.name_path_members(members).first() else {
            return false;
        };
        let matching = {
            let mut matches = self
                .local_symbols
                .iter()
                .filter(|(candidate, _)| candidate == name.as_str());
            match (matches.next(), matches.next()) {
                (Some((_, symbol)), None) => Some(Ok(*symbol)),
                (Some(_), Some(_)) => Some(Err(crate::source_symbols::UnresolvedName::Ambiguous)),
                (None, _) => None,
            }
        };
        let Some(symbol) = matching else {
            return false;
        };
        let symbol = match symbol {
            Ok(symbol) if symbol.is_valid() => symbol,
            Ok(_) => return true,
            Err(outcome) => {
                self.expression_table
                    .set_unresolved_name(expression, outcome);
                return true;
            }
        };
        if let ExpressionNode::Name(path) = self.expression_table.expression_mut(expression) {
            path.head_symbol = symbol;
            if members.count() == 1 {
                path.symbol = symbol;
            }
        }
        if member_symbols.count() != 0 {
            self.expression_table
                .set_name_path_member_symbol_at_offset(member_symbols, 0, symbol);
        }
        true
    }

    fn assign_type_arguments(
        &mut self,
        arguments: impl IntoIterator<Item = arena::Handle<crate::source_resolved::types::TypeReference>>,
    ) {
        if let Some(parameters) = self.local_type_parameters {
            for reference in arguments {
                let mut target = std::mem::replace(
                    self.child_type_references.get_mut(reference),
                    crate::source_resolved::types::TypeReference::Unit,
                );
                crate::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
                    self.symbols,
                    self.child_type_references,
                    self.type_constraints,
                    parameters,
                    &mut target,
                );
                *self.child_type_references.get_mut(reference) = target;
            }
        }
    }

    fn assign(&mut self, expression: ExpressionHandle) {
        enum Action {
            Done,
            One(ExpressionHandle),
            Two(ExpressionHandle, ExpressionHandle),
            Match(crate::source_resolved::expression::TableMatchExpression),
            Atomic {
                value: ExpressionHandle,
                result: ExpressionHandle,
            },
            ArrayLiteral(arena::HandleSpan<ExpressionHandle>),
            Binary {
                left: ExpressionHandle,
                right: ExpressionHandle,
                operator: BinaryOperator,
            },
            Call {
                receiver: ExpressionHandle,
                arguments: arena::HandleSpan<ExpressionHandle>,
                target_symbol: SymbolHandle,
                has_machine_arguments: bool,
            },
            Cast {
                value: ExpressionHandle,
                target_type: arena::Handle<crate::source_resolved::types::TypeReference>,
                semantic_domain_arguments:
                    arena::HandleSpan<crate::source_resolved::types::TypeReference>,
            },
            Range {
                start: ExpressionHandle,
                end: ExpressionHandle,
            },
            Membership {
                value: ExpressionHandle,
                domain: arena::HandleSpan<DiagnosticName>,
                domain_arguments: arena::HandleSpan<crate::source_resolved::types::TypeReference>,
            },
            Member {
                receiver: ExpressionHandle,
            },
            StructLiteral(
                arena::HandleSpan<crate::source_resolved::expression::TableStructLiteralField>,
            ),
            Name(TableNamePath),
            RequirementBinding(ExpressionHandle),
        }

        let action = match self.expression_table.expression(expression) {
            // Typing refuses a block value in a fact.
            ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::String(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => Action::Done,
            ExpressionNode::Match(dispatch) => Action::Match(*dispatch),
            ExpressionNode::Atomic(atomic) => Action::Atomic {
                value: atomic.value,
                result: atomic.result,
            },
            ExpressionNode::ArrayLiteral(values) => Action::ArrayLiteral(*values),
            ExpressionNode::Binary(binary) => Action::Binary {
                left: binary.left,
                right: binary.right,
                operator: binary.operator,
            },
            ExpressionNode::Call(call) => Action::Call {
                receiver: call.receiver,
                arguments: call.arguments,
                target_symbol: call.target_symbol,
                has_machine_arguments: !call.machine_arguments.is_empty(),
            },
            ExpressionNode::Cast(cast) => Action::Cast {
                value: cast.value,
                target_type: cast.target_type,
                semantic_domain_arguments: cast.semantic_domain_arguments,
            },
            ExpressionNode::Indexed(indexed) => Action::Two(indexed.collection, indexed.index),
            ExpressionNode::Range(range) => Action::Range {
                start: range.start,
                end: range.end,
            },
            ExpressionNode::Membership(membership) => Action::Membership {
                value: membership.value,
                domain: membership.domain,
                domain_arguments: membership.domain_arguments,
            },
            ExpressionNode::Member(member) => Action::Member {
                receiver: member.receiver,
            },
            ExpressionNode::Borrow(inner) => Action::One(inner.target),
            ExpressionNode::Unary(unary) => Action::One(unary.operand),
            ExpressionNode::StructLiteral(struct_literal) => {
                Action::StructLiteral(struct_literal.fields)
            }
            ExpressionNode::Name(path) => Action::Name(*path),
            ExpressionNode::RequirementBinding(binding) => {
                Action::RequirementBinding(binding.machine)
            }
        };

        match action {
            Action::Done => {}
            Action::One(child) => self.assign(child),
            Action::Two(first, second) => {
                self.assign(first);
                self.assign(second);
            }
            Action::Match(dispatch) => {
                for subject in self
                    .expression_table
                    .match_subject_values(dispatch)
                    .collect::<Vec<_>>()
                {
                    self.assign(subject);
                }
                for arm_offset in 0..dispatch.arms.len() {
                    let arm = self.expression_table.match_arms(dispatch.arms)[arm_offset];
                    for pattern in self
                        .expression_table
                        .match_row_dependencies(&arm)
                        .collect::<Vec<_>>()
                    {
                        self.assign(pattern);
                    }
                    for pattern_offset in 0..arm.patterns.len() {
                        if let crate::source_resolved::expression::MatchPattern::Destructure(
                            pattern,
                        ) = self.expression_table.match_patterns(arm.patterns)[pattern_offset]
                        {
                            crate::names::expression_paths::assign_pattern_field_symbols(
                                self.symbols,
                                self.expression_table,
                                pattern,
                            );
                        }
                    }
                    self.assign(arm.value);
                }
            }
            Action::Atomic { value, result } => {
                self.assign(value);
                if result.is_valid() {
                    self.assign(result);
                }
            }
            Action::ArrayLiteral(values) => {
                for offset in 0..values.len() {
                    let value = self.expression_table.expression_handles(values)[offset];
                    self.assign(value);
                }
            }
            Action::Binary {
                left,
                right,
                operator,
            } => {
                self.assign(left);
                let selection_count = self.case_selections.len();
                if operator == BinaryOperator::And {
                    self.collect_case_selections(left);
                }
                self.assign(right);
                self.case_selections.truncate(selection_count);
            }
            Action::Call {
                receiver,
                arguments,
                target_symbol,
                has_machine_arguments,
            } => {
                if receiver.is_valid() {
                    self.assign(receiver);
                }
                for offset in 0..arguments.len() {
                    let argument = self.expression_table.expression_handles(arguments)[offset];
                    self.assign(argument);
                }
                // A declaration predicate takes the same source-scoped
                // static namespace as an ordinary body or callable clause.
                let normalized = crate::names::targets::normalize_expression_module_call(
                    self.symbols,
                    self.local_type_parameters.unwrap_or_default(),
                    self.expression_table,
                    expression,
                );
                if normalized.is_none()
                    && !receiver.is_valid()
                    && !target_symbol.is_valid()
                    && let Some((target_symbol, unresolved_name)) = match self
                        .expression_table
                        .expression(expression)
                    {
                        ExpressionNode::Call(call) => {
                            let target_str = call.target.as_str();
                            let mut lexical_matches = self
                                .local_symbols
                                .iter()
                                .filter(|(name, _)| name == target_str);
                            Some(match (lexical_matches.next(), lexical_matches.next()) {
                                (Some((_, symbol)), None) => {
                                    (*symbol, crate::source_symbols::UnresolvedName::Unserved)
                                }
                                (Some(_), Some(_)) => (
                                    SymbolHandle::invalid(),
                                    crate::source_symbols::UnresolvedName::Ambiguous,
                                ),
                                (None, _) => {
                                    let selected =
                                        resolve_free_call_target_symbol(self.symbols, &call.target);
                                    let outcome = if selected.is_valid() {
                                        Default::default()
                                    } else {
                                        crate::names::paths::unresolved_scoped_call_name(
                                            self.symbols,
                                            SymbolHandle::invalid(),
                                            &[],
                                            &call.target,
                                        )
                                    };
                                    (selected, outcome)
                                }
                            })
                        }
                        _ => None,
                    }
                {
                    self.expression_table
                        .set_unresolved_name(expression, unresolved_name);
                    if let ExpressionNode::Call(call) =
                        self.expression_table.expression_mut(expression)
                    {
                        call.target_symbol = target_symbol;
                    }
                }
                if has_machine_arguments {
                    let mut machine_arguments = if let ExpressionNode::Call(call) =
                        self.expression_table.expression_mut(expression)
                    {
                        std::mem::take(&mut call.machine_arguments)
                    } else {
                        Default::default()
                    };
                    for argument in &mut machine_arguments {
                        self.assign_static_argument(argument);
                    }
                    if let ExpressionNode::Call(call) =
                        self.expression_table.expression_mut(expression)
                    {
                        call.machine_arguments = machine_arguments;
                    }
                }
            }
            Action::Cast {
                value,
                target_type,
                semantic_domain_arguments,
            } => {
                self.assign_type_arguments(
                    once(target_type).chain(semantic_domain_arguments.handles()),
                );
                self.assign(value);
            }
            Action::Range { start, end } => {
                if start.is_valid() {
                    self.assign(start);
                }
                if end.is_valid() {
                    self.assign(end);
                }
            }
            Action::Membership {
                value,
                domain,
                domain_arguments,
            } => {
                if !domain_arguments.is_empty() {
                    self.assign_type_arguments(domain_arguments.handles());
                }
                self.assign(value);
                assign_membership_symbol(
                    self.symbols,
                    None,
                    self.expression_table,
                    domain,
                    expression,
                );
            }
            Action::Member { receiver } => {
                let logical_receiver = self.logical_data_subject
                    && matches!(self.expression_table.expression(receiver),
                    ExpressionNode::Name(path)
                    if self.expression_table.name_path_members(path.members).len() == 1
                        && self.expression_table.name_path_members(path.members)[0].as_str() == "self");
                if logical_receiver {
                    let logical_field = match self.expression_table.expression(expression) {
                        ExpressionNode::Member(member) => {
                            let member_str = member.member.as_str();
                            let mut candidates = self
                                .local_symbols
                                .iter()
                                .filter(|(name, symbol)| {
                                    name == member_str
                                        && self.symbols.get(*symbol).kind == SymbolKind::Field
                                })
                                .map(|(_, symbol)| *symbol);
                            match (candidates.next(), candidates.next()) {
                                (Some(symbol), None) => Some((symbol, member.member.clone())),
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    if let Some((symbol, member)) = logical_field {
                        let members = self.expression_table.reserve_name_path_members(1);
                        self.expression_table
                            .set_name_path_member_at_offset(members, 0, member);
                        let member_symbols =
                            self.expression_table.reserve_name_path_member_symbols(1);
                        self.expression_table.set_name_path_member_symbol_at_offset(
                            member_symbols,
                            0,
                            symbol,
                        );
                        *self.expression_table.expression_mut(expression) = ExpressionNode::Name(
                            TableNamePath::new(members, member_symbols, symbol, symbol),
                        );
                        return;
                    }
                }
                self.assign(receiver);
                self.assign_guarded_case_member(expression);
            }
            Action::StructLiteral(fields) => {
                for offset in 0..fields.len() {
                    let value = self.expression_table.struct_fields(fields)[offset].value;
                    self.assign(value);
                }
                assign_struct_literal_symbols(
                    self.symbols,
                    None,
                    self.expression_table,
                    expression,
                );
            }
            Action::Name(path) => {
                if path.static_application.is_valid() {
                    if let Some(written) = crate::names::propositions::foundation_arguments(
                        self.symbols,
                        SymbolHandle::invalid(),
                        self.local_type_parameters.unwrap_or(&[]),
                        self.child_type_references,
                        self.expression_table,
                        expression,
                    ) {
                        for argument in written {
                            self.assign(argument);
                        }
                    }
                    return;
                }
                if path.head_symbol.is_valid() || path.symbol.is_valid() {
                    return;
                }
                if self.assign_lexical_subject(path.members, path.member_symbols, expression) {
                    return;
                }
                if crate::names::expressions::normalize_qualified_case_value(
                    self.symbols,
                    None,
                    self.expression_table,
                    &path,
                    expression,
                ) {
                    return;
                }
                let members = self.expression_table.name_path_members(path.members);
                if members.is_empty()
                    || matches!(members, [member] if language_core::is_reserved_result(member.as_str()))
                {
                    return;
                }
                let (head, symbol) = crate::names::paths::resolve_state_scoped_table_path(
                    self.symbols,
                    SymbolHandle::invalid(),
                    SymbolHandle::invalid(),
                    self.expression_table,
                    &path,
                    None,
                );
                let member_symbols =
                    crate::names::paths::resolve_state_scoped_table_path_member_symbols(
                        self.symbols,
                        SymbolHandle::invalid(),
                        SymbolHandle::invalid(),
                        self.expression_table,
                        &path,
                    );
                if !symbol.is_valid() {
                    let outcome = crate::names::paths::unresolved_scoped_name(
                        self.symbols,
                        SymbolHandle::invalid(),
                        SymbolHandle::invalid(),
                        self.expression_table.name_path_members(path.members),
                    );
                    self.expression_table
                        .set_unresolved_name(expression, outcome);
                    return;
                }
                for (offset, selected) in (0u32..).zip(member_symbols) {
                    self.expression_table.set_name_path_member_symbol_at_offset(
                        path.member_symbols,
                        offset,
                        selected,
                    );
                }
                if let ExpressionNode::Name(path) = self.expression_table.expression_mut(expression)
                {
                    path.head_symbol = head;
                    path.symbol = symbol;
                }
            }
            Action::RequirementBinding(machine) => {
                self.assign(machine);
                crate::names::expressions::assign_requirement_binding_symbols(
                    self.symbols,
                    self.expression_table,
                    expression,
                );
            }
        }
    }
}

/*
    The domain an alias or other non-membership spelling names. This is the
    membership pool: module-local owners outrank other tiers, and equal
    display paths are one candidate. A signature-free unique hit does not
    get its own answer.
*/
fn resolve_domain_symbol(
    symbols: &SymbolTable,
    name: &str,
    reference: source_text::SourceSpan,
) -> SymbolHandle {
    match crate::names::lookup::membership_domain_lookup(symbols, name, reference) {
        crate::names::lookup::DomainMembership::Unique(symbol) => symbol,
        crate::names::lookup::DomainMembership::NotFound
        | crate::names::lookup::DomainMembership::Multiple { .. } => SymbolHandle::invalid(),
    }
}

/*
    A proof-fact membership uses that same domain, then still rejects a
    competing case. Binding the domain and erasing the case would accept a
    spelling expression membership refuses.
*/
fn proof_fact_membership_domain(
    symbols: &SymbolTable,
    name: &str,
    reference: source_text::SourceSpan,
) -> SymbolHandle {
    match membership_selection(symbols, name, reference) {
        Ok(Some(MembershipSelection::Domain(symbol))) => symbol,
        _ => SymbolHandle::invalid(),
    }
}
