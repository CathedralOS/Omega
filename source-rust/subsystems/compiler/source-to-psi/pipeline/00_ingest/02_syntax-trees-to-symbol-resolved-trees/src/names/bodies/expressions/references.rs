use crate::source_symbols::{JoinedPath, SymbolTable};
use symbols::{SymbolHandle, SymbolKind};

use crate::names::expression_paths::{
    needs_declared_projection, resolve_expression_table_call_target_symbol,
    resolve_expression_table_member_symbol, resolve_expression_table_receiver_path_symbols,
    stamp_receiver_path_symbols_in_table,
};
use crate::names::lookup::{
    child_symbol_by_kinds, diagnostic_path_source_span, top_level_symbol_for_source,
};
use crate::names::paths::{
    resolve_path_members_from_head, resolve_state_scoped_table_path,
    resolve_state_scoped_table_path_member_symbols,
};
use crate::names::scopes::MachineScope;
use crate::names::targets::assign_call_machine_argument_symbols;
use crate::source_resolved::data::TypeParameterKind;
use crate::source_resolved::expression::ExpressionHandle;
use crate::source_resolved::expression::ExpressionNode;
use crate::source_resolved::expression::ExpressionTable;
use crate::source_resolved::expression::TableCallExpression;
use crate::source_resolved::expression::TableNamePath;
use crate::source_resolved::expression::TableStructLiteral;
use crate::source_resolved::expression::TableStructLiteralField;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::StateParameter;
use crate::source_resolved::statement::Statement;

/*
    The spelled member names of a `self`-rooted receiver path, root -> leaf
    (`["self", "p"]` for the receiver `self.p`). `None` for non-place receivers
    (calls, literals, indexed). Mirrors the state-call plan's receiver walk and
    validation's `receiver_member_chain` at this layer.
*/
fn spelled_receiver_chain(
    expression_table: &ExpressionTable,
    receiver: ExpressionHandle,
) -> Option<Vec<&str>> {
    if !receiver.is_valid() {
        return None;
    }
    match expression_table.expression(receiver) {
        ExpressionNode::Name(path) if !path.static_application.is_valid() => {
            let members = expression_table.name_path_members(path.members);
            (!members.is_empty()).then(|| members.iter().map(DiagnosticName::as_str).collect())
        }
        ExpressionNode::Member(member) => {
            let mut chain = spelled_receiver_chain(expression_table, member.receiver)?;
            chain.push(member.member.as_str());
            Some(chain)
        }
        ExpressionNode::Borrow(inner) => spelled_receiver_chain(expression_table, inner.target),
        _ => None,
    }
}

/*
    The leaf FIELD symbol of a NESTED `self`-rooted receiver chain: walk the
    chain's declared field types to the leaf's OWNER type, then look up the leaf
    field in that data's symbol. `["self", "p", "a"]` -> field `a` in `PairD`'s
    data symbol. `None` for direct (`len < 3`) chains -- those resolve by the
    normal machine-child lookup -- or when any hop is unresolvable. Rung 2b of
    the receiver-place staircase.
*/
fn nested_receiver_leaf_field_symbol(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    chain: &[&str],
) -> SymbolHandle {
    if chain.len() < 3 {
        return SymbolHandle::invalid();
    }
    let leaf = chain[chain.len() - 1];
    let Some(owner_type) = machine.nested_self_chain_type(&chain[..chain.len() - 1]) else {
        return SymbolHandle::invalid();
    };
    let owner_data = owner_type;
    if !owner_data.is_valid() {
        return SymbolHandle::invalid();
    }
    child_symbol_by_kinds(
        symbols,
        owner_data,
        &[SymbolKind::Field, SymbolKind::Variant],
        leaf,
    )
}

/*
    The callee STATE symbol for a method called on a NESTED `self`-rooted
    receiver (`self.p.a.stored()` -> `BoxI::stored`'s state): walk the full
    receiver chain to the leaf TYPE, then resolve the method on the machine
    attached to that type. `None` for direct chains or unresolvable hops.
*/
fn nested_receiver_call_target_symbol(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    receiver_chain: &[&str],
    target: &DiagnosticName,
) -> SymbolHandle {
    if receiver_chain.len() < 3 {
        return SymbolHandle::invalid();
    }
    let Some(leaf_type) = machine.nested_self_chain_type(receiver_chain) else {
        return SymbolHandle::invalid();
    };
    machine.attached_call_target(symbols, leaf_type, target)
}

#[allow(clippy::too_many_arguments)]
pub(in crate::names) fn assign_call_symbol(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    receiver: ExpressionHandle,
    expression: ExpressionHandle,
) {
    let (head_symbol, symbol) = resolve_expression_table_receiver_path_symbols(
        symbols,
        machine,
        state_symbol,
        expression_table,
        receiver,
    );
    if symbol.is_valid() {
        stamp_receiver_path_symbols_in_table(expression_table, receiver, head_symbol, symbol);
    }

    let callback_relation =
        if let ExpressionNode::Call(call) = expression_table.expression(expression) {
            crate::names::expression_paths::resolve_callback_result_relation(
                machine,
                state_symbol,
                call,
                expression_table,
                symbols,
            )
        } else {
            None
        };
    let normalized = callback_relation.or_else(|| {
        crate::names::targets::normalize_expression_module_call(
            symbols,
            machine.type_parameters,
            expression_table,
            expression,
        )
    });
    let mut target_symbol = normalized.unwrap_or_else(|| {
        if let ExpressionNode::Call(call) = expression_table.expression(expression) {
            resolve_expression_table_call_target_symbol(
                machine,
                parameters,
                state_symbol,
                call,
                expression_table,
                child_type_references,
                symbols,
            )
        } else {
            SymbolHandle::invalid()
        }
    });
    if normalized.is_none()
        && !target_symbol.is_valid()
        && !needs_declared_projection(expression_table, receiver)
        && let Some(receiver_chain) = spelled_receiver_chain(expression_table, receiver)
        && let ExpressionNode::Call(call) = expression_table.expression(expression)
    {
        target_symbol =
            nested_receiver_call_target_symbol(symbols, machine, &receiver_chain, &call.target);
    }
    if let ExpressionNode::Call(resolved) = expression_table.expression_mut(expression) {
        resolved.target_symbol = target_symbol;
        if let Some(binder) = callback_relation {
            resolved.callback_result_relation = binder;
        }
        if !resolved.machine_arguments.is_empty() {
            let mut arguments = std::mem::take(&mut resolved.machine_arguments);
            let target = resolved.target.clone();
            let has_receiver = resolved.receiver.is_valid();
            assign_call_machine_argument_symbols(
                symbols,
                machine,
                state_symbol,
                expression_table,
                child_type_references,
                &target,
                target_symbol,
                has_receiver,
                &mut arguments,
            );
            if let ExpressionNode::Call(resolved) = expression_table.expression_mut(expression) {
                resolved.machine_arguments = arguments;
            }
        }
    }
    if target_symbol.is_valid() {
        expression_table.set_unresolved_name(expression, Default::default());
    } else if let ExpressionNode::Call(call) = expression_table.expression(expression) {
        let unresolved_name =
            compute_unresolved_call_name(symbols, machine, parameters, expression_table, call);
        expression_table.set_unresolved_name(expression, unresolved_name);
    }
}

fn compute_unresolved_call_name(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    expression_table: &ExpressionTable,
    call: &TableCallExpression,
) -> crate::source_symbols::UnresolvedName {
    if !call.receiver.is_valid() {
        unresolved_call_name(
            symbols,
            machine,
            parameters,
            &[],
            SymbolHandle::invalid(),
            &call.target,
        )
    } else if let ExpressionNode::Name(path) = expression_table.expression(call.receiver) {
        unresolved_call_name(
            symbols,
            machine,
            parameters,
            expression_table.name_path_members(path.members),
            path.symbol,
            &call.target,
        )
    } else {
        Default::default()
    }
}

/// Signature clauses and bodies retain the same occurrence-level lookup evidence.
pub(in crate::names) fn retain_unresolved_call(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    expression_table: &mut ExpressionTable,
    call: &TableCallExpression,
    target_symbol: SymbolHandle,
    expression: ExpressionHandle,
) {
    let unresolved_name = if target_symbol.is_valid() {
        Default::default()
    } else {
        compute_unresolved_call_name(symbols, machine, parameters, expression_table, call)
    };
    expression_table.set_unresolved_name(expression, unresolved_name);
}

/// Calls and values share the same lexical frontier. A retained callable
/// value is an unserved selection, never evidence that its name is absent.
/// A call qualified by a resolved trait checks that trait's full requirement
/// scope (including inherited requirements) so a missing member is retained as
/// `NoVisibleDeclaration` while an overloaded family stays `Ambiguous`.
pub(in crate::names) fn unresolved_call_name(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    receiver: &[DiagnosticName],
    receiver_symbol: SymbolHandle,
    target: &DiagnosticName,
) -> crate::source_symbols::UnresolvedName {
    let head = receiver.first().unwrap_or(target);
    if lexical_value_head(machine, parameters, head.as_str(), !receiver.is_empty()).is_valid() {
        return Default::default();
    }
    if !receiver.is_empty()
        && receiver_symbol.is_valid()
        && symbols.get(receiver_symbol).kind == SymbolKind::Trait
        && machine.lexical_requirements.has_scopes()
    {
        return match machine.lexical_requirements.lookup_in(
            symbols,
            receiver_symbol,
            target.as_str(),
        ) {
            crate::names::scopes::RequirementLookup::NotFound => {
                crate::source_symbols::UnresolvedName::NoVisibleDeclaration
            }
            crate::names::scopes::RequirementLookup::Ambiguous => {
                crate::source_symbols::UnresolvedName::Ambiguous
            }
            crate::names::scopes::RequirementLookup::Unique(_) => Default::default(),
        };
    }
    crate::names::paths::unresolved_scoped_call_name(symbols, machine.symbol, receiver, target)
}

pub(in crate::names) fn assign_member_symbol(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    state_symbol: SymbolHandle,
    expression_table: &mut ExpressionTable,
    receiver: ExpressionHandle,
    member_name: &DiagnosticName,
    expression: ExpressionHandle,
) {
    let qualifier_symbol =
        if let ExpressionNode::Member(member) = expression_table.expression(expression) {
            if member.case_variant.is_some() {
                return;
            }
            member
                .qualifier
                .as_ref()
                .map(|qualifier| top_level_symbol_for_source(symbols, SymbolKind::Trait, qualifier))
        } else {
            None
        };
    if let Some(qualifier_symbol) = qualifier_symbol {
        if let ExpressionNode::Member(member) = expression_table.expression_mut(expression) {
            member.qualifier_symbol = qualifier_symbol;
        }
        return;
    }
    let mut member_symbol = resolve_expression_table_member_symbol(
        symbols,
        machine,
        state_symbol,
        expression_table,
        receiver,
        member_name,
    );
    if !member_symbol.is_valid()
        && let Some(mut chain) = spelled_receiver_chain(expression_table, receiver)
    {
        chain.push(member_name.as_str());
        member_symbol = nested_receiver_leaf_field_symbol(symbols, machine, &chain);
    }
    if !member_symbol.is_valid() {
        return;
    }
    let case_variant =
        if let ExpressionNode::SavedSubject(saved) = expression_table.expression(receiver) {
            expression_table
                .name_path_node(saved.pattern_head)
                .filter(|head| {
                    head.symbol.is_valid() && symbols.get(head.symbol).kind == SymbolKind::Variant
                })
                .and_then(|head| {
                    expression_table
                        .name_path_members(head.members)
                        .last()
                        .cloned()
                })
        } else {
            None
        };
    if let ExpressionNode::Member(member) = expression_table.expression_mut(expression) {
        member.member_symbol = member_symbol;
        member.case_variant = case_variant.map(Box::new);
    }
}

pub(in crate::names) fn assign_membership_symbol(
    symbols: &SymbolTable,
    aliases: Option<
        &arena::OrderedRootArena<crate::source_resolved::type_aliases::TypeAliasDefinition>,
    >,
    expression_table: &mut ExpressionTable,
    domain: arena::HandleSpan<DiagnosticName>,
    expression: ExpressionHandle,
) {
    let name = expression_table.name_path_members(domain).joined_path();
    let members = expression_table.name_path_members(domain);
    let reference_span = diagnostic_path_source_span(members);
    let selected = crate::names::membership_selection(symbols, &name, reference_span);
    let (domain_symbol, case_type_symbol, case_symbol) = match selected {
        Ok(Some(crate::names::MembershipSelection::Domain(domain))) => {
            (domain, SymbolHandle::invalid(), SymbolHandle::invalid())
        }
        Ok(Some(crate::names::MembershipSelection::Case { owner, case })) => {
            (SymbolHandle::invalid(), owner, case)
        }
        // `value is Alias::Case` selects the case of the alias's carrier.
        Ok(None) => match aliases.and_then(|aliases| {
            crate::names::lookup::alias_case_carrier(symbols, aliases, &name, reference_span)
        }) {
            Some((owner, case)) => (
                SymbolHandle::invalid(),
                owner,
                child_symbol_by_kinds(symbols, owner, &[SymbolKind::Variant], case),
            ),
            None => (
                SymbolHandle::invalid(),
                SymbolHandle::invalid(),
                SymbolHandle::invalid(),
            ),
        },
        _ => (
            SymbolHandle::invalid(),
            SymbolHandle::invalid(),
            SymbolHandle::invalid(),
        ),
    };
    if let ExpressionNode::Membership(membership) = expression_table.expression_mut(expression) {
        membership.domain_symbol = domain_symbol;
        membership.case_type_symbol = case_type_symbol;
        membership.case_symbol = case_symbol;
    }
}

/*
    Select only bindings already in the lexical value frontier. Later locals
    in the state arena must not capture an earlier reference.
*/
pub(in crate::names) fn lexical_value_head(
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    member: &str,
    has_suffix: bool,
) -> SymbolHandle {
    // A multi-part name is a static selection. Dot access has a separate
    // member node whose receiver is resolved as an ordinary value.
    if has_suffix {
        return machine
            .type_parameters
            .iter()
            .find(|parameter| parameter.name.as_str() == member)
            .map_or_else(SymbolHandle::invalid, |parameter| parameter.symbol);
    }
    machine
        .prior_statements
        .iter()
        .rev()
        .find_map(|statement| match statement {
            Statement::LocalData(local) if local.name.as_str() == member => Some(local.symbol),
            _ => None,
        })
        .or_else(|| {
            parameters
                .iter()
                .find(|parameter| parameter.name.as_str() == member)
                .map(|parameter| parameter.symbol)
        })
        .or_else(|| {
            machine
                .type_parameters
                .iter()
                .find(|parameter| {
                    parameter.name.as_str() == member
                        && matches!(
                            parameter.kind,
                            TypeParameterKind::Type
                                | TypeParameterKind::Const { .. }
                                | TypeParameterKind::Value { .. }
                        )
                })
                .map(|parameter| parameter.symbol)
        })
        .unwrap_or_else(SymbolHandle::invalid)
}

pub(in crate::names) fn assign_name_symbol(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut ExpressionTable,
    path: &TableNamePath,
    expression: ExpressionHandle,
) {
    assign_name_in_role(
        symbols,
        machine,
        parameters,
        state_symbol,
        expression_table,
        path,
        expression,
        NameRole::Value,
    );
}

pub(in crate::names) fn assign_pattern_head_symbol(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut ExpressionTable,
    path: &TableNamePath,
    expression: ExpressionHandle,
) {
    assign_name_in_role(
        symbols,
        machine,
        parameters,
        state_symbol,
        expression_table,
        path,
        expression,
        NameRole::PatternHead,
    );
}

/*
    A selector keeps declaration identity; a value use may construct a
    payload-free case. Namespace and lexical-supplier resolution is shared.
*/
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::names) enum NameRole {
    Value,
    PatternHead,
}

fn assign_name_in_role(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut ExpressionTable,
    path: &TableNamePath,
    expression: ExpressionHandle,
    role: NameRole,
) {
    if path.static_application.is_valid() {
        return;
    }
    let mut lookup_state = state_symbol;
    if let [member, suffix @ ..] = expression_table.name_path_members(path.members) {
        let symbol = lexical_value_head(machine, parameters, member.as_str(), !suffix.is_empty());
        if symbol.is_valid() {
            let leaf = if suffix.is_empty() {
                expression_table.set_name_path_member_symbol_at_offset(
                    path.member_symbols,
                    0,
                    symbol,
                );
                symbol
            } else {
                let member_symbols = resolve_path_members_from_head(symbols, symbol, suffix);
                let leaf = member_symbols
                    .last()
                    .copied()
                    .unwrap_or_else(SymbolHandle::invalid);
                for (offset, member_symbol) in (0u32..).zip(member_symbols) {
                    expression_table.set_name_path_member_symbol_at_offset(
                        path.member_symbols,
                        offset,
                        member_symbol,
                    );
                }
                leaf
            };
            if let ExpressionNode::Name(path) = expression_table.expression_mut(expression) {
                path.head_symbol = symbol;
                path.symbol = leaf;
            }
            return;
        }
        lookup_state = SymbolHandle::invalid();
    }

    let (mut head_symbol, mut symbol) = resolve_state_scoped_table_path(
        symbols,
        machine.symbol,
        lookup_state,
        expression_table,
        path,
        None,
    );
    if role == NameRole::Value
        && (!head_symbol.is_valid()
            || matches!(
                symbols.get(head_symbol).kind,
                SymbolKind::Data | SymbolKind::Module | SymbolKind::TypeAlias
            ))
        && normalize_qualified_case_value(
            symbols,
            Some(machine.type_aliases),
            expression_table,
            path,
            expression,
        )
    {
        return;
    }

    let mut member_symbols = if symbol.is_valid() {
        resolve_state_scoped_table_path_member_symbols(
            symbols,
            machine.symbol,
            lookup_state,
            expression_table,
            path,
        )
    } else {
        Vec::new()
    };
    if role == NameRole::PatternHead && !symbol.is_valid() {
        let members = expression_table.name_path_members(path.members);
        if members.len() >= 2 {
            let joined = members.joined_path();
            let reference = diagnostic_path_source_span(members);
            if let Ok(Some(crate::names::MembershipSelection::Domain(domain))) =
                crate::names::membership_selection(symbols, &joined, reference)
            {
                symbol = domain;
                member_symbols = crate::names::paths::qualified_declaration_owners(
                    symbols,
                    members,
                    head_symbol,
                );
                member_symbols.push(domain);
            } else if let Some((owner, case)) = crate::names::lookup::alias_case_carrier(
                symbols,
                machine.type_aliases,
                &joined,
                reference,
            ) {
                // A transparent alias adds no case owner: the selector names
                // the underlying carrier and its case.
                let case = child_symbol_by_kinds(symbols, owner, &[SymbolKind::Variant], case);
                member_symbols = vec![SymbolHandle::invalid(); members.len() - 2];
                member_symbols.extend([owner, case]);
                head_symbol = owner;
                symbol = case;
            }
        }
    }
    if !symbol.is_valid() && head_symbol.is_valid() {
        let members = expression_table.name_path_members(path.members);
        if let [_, suffix @ .., target] = members {
            let mut owner_path = resolve_path_members_from_head(symbols, head_symbol, suffix);
            if let Some(owner) = owner_path.last() {
                let selected = machine.attached_call_target(symbols, *owner, target);
                if selected.is_valid() {
                    owner_path.push(selected);
                    member_symbols = owner_path;
                    symbol = selected;
                }
            }
        }
    }
    // `bind_constant_uses` selects a constant through its source-scoped
    // name, a type-scoped one such as `FloatFormat::BINARY64` included.
    // Completing deferred bodies binds the same contract again. This
    // lookup searches only the carrier's members and finds no leaf, so
    // the use keeps the constant already selected for it: the path
    // resolves through its carrier and ends at that constant.
    if !symbol.is_valid()
        && symbols.symbols().nodes().is_valid(path.symbol)
        && symbols.get(path.symbol).kind == SymbolKind::Const
    {
        symbol = path.symbol;
        let members = expression_table.name_path_members(path.members);
        member_symbols =
            crate::names::paths::qualified_declaration_owners(symbols, members, head_symbol);
        member_symbols.push(symbol);
    }
    if symbol.is_valid()
        && member_symbols.len() == path.members.count() as usize
        && member_symbols.last().is_some_and(|last| last.is_valid())
    {
        for (offset, member_symbol) in member_symbols.into_iter().enumerate() {
            expression_table.set_name_path_member_symbol_at_offset(
                path.member_symbols,
                offset
                    .try_into()
                    .expect("name path member symbol count overflow"),
                member_symbol,
            );
        }
    }
    if head_symbol.is_valid()
        && let ExpressionNode::Name(path) = expression_table.expression_mut(expression)
    {
        path.head_symbol = head_symbol;
        path.symbol = symbol;
    }
    let predicate_subject = matches!(expression_table.name_path_members(path.members), [name] if name.as_str() == "self")
        && matches!(
            symbols.get(machine.symbol).kind,
            SymbolKind::Data | SymbolKind::Domain
        );
    let unresolved_name =
        if symbol.is_valid() || path.reserved_result_of.is_valid() || predicate_subject {
            Default::default()
        } else {
            crate::names::paths::unresolved_scoped_name(
                symbols,
                machine.symbol,
                lookup_state,
                expression_table.name_path_members(path.members),
            )
        };
    expression_table.set_unresolved_name(expression, unresolved_name);
}

/*
    Qualified payload-free case values and braces share construction after lexical binding has
    selected the value frontier. Package aliases need no invented declaration
    symbols: the existing constructor selector retains their source authority.
    Membership has a separate domain-path node and never enters this value route.
*/
pub(in crate::names) fn normalize_qualified_case_value(
    symbols: &SymbolTable,
    aliases: Option<
        &arena::OrderedRootArena<crate::source_resolved::type_aliases::TypeAliasDefinition>,
    >,
    expression_table: &mut ExpressionTable,
    path: &TableNamePath,
    expression: ExpressionHandle,
) -> bool {
    let members = expression_table.name_path_members(path.members);
    if members.len() < 2 {
        return false;
    }
    let name = members.joined_path();
    let source_span = diagnostic_path_source_span(members);
    let (owner, case_symbol, case) =
        match crate::names::qualified_payload_free_case_type_through_aliases(
            symbols,
            aliases,
            &name,
            source_span,
        ) {
            Ok(Some(selected)) => selected,
            Ok(None) => return false,
            Err(_) => return true,
        };
    let case_name = members
        .last()
        .expect("case path has at least two members")
        .clone();
    let owner_name = &name[..name.len() - case.len() - 2];
    *expression_table.expression_mut(expression) =
        ExpressionNode::StructLiteral(Box::new(TableStructLiteral {
            zero_omitted_fields: false,
            application_type: Default::default(),
            type_name: DiagnosticName::new(owner_name, source_span),
            type_symbol: owner,
            case_name: Some(case_name),
            case_symbol: Some(case_symbol),
            fields: Default::default(),
        }));
    true
}

pub(in crate::names) fn assign_requirement_binding_symbols(
    symbols: &SymbolTable,
    expression_table: &mut ExpressionTable,
    expression: ExpressionHandle,
) {
    let (trait_symbol, requirement_symbol, needs_write) =
        match expression_table.expression(expression) {
            ExpressionNode::RequirementBinding(binding) => {
                let trait_symbol =
                    top_level_symbol_for_source(symbols, SymbolKind::Trait, &binding.trait_name);
                let requirement_symbol = if trait_symbol.is_valid() {
                    child_symbol_by_kinds(
                        symbols,
                        trait_symbol,
                        &[SymbolKind::State],
                        binding.requirement.as_str(),
                    )
                } else {
                    SymbolHandle::invalid()
                };
                let needs_write = binding.trait_symbol != trait_symbol
                    || binding.requirement_symbol != requirement_symbol;
                (trait_symbol, requirement_symbol, needs_write)
            }
            _ => return,
        };
    if needs_write
        && let ExpressionNode::RequirementBinding(node) =
            expression_table.expression_mut(expression)
    {
        node.trait_symbol = trait_symbol;
        node.requirement_symbol = requirement_symbol;
    }
}

pub(in crate::names) fn assign_struct_literal_symbols(
    symbols: &SymbolTable,
    aliases: Option<
        &arena::OrderedRootArena<crate::source_resolved::type_aliases::TypeAliasDefinition>,
    >,
    expression_table: &mut ExpressionTable,
    expression: ExpressionHandle,
) {
    let (fields_span, type_symbol, case_symbol, split_names, header_needs_write) =
        match expression_table.expression(expression) {
            ExpressionNode::StructLiteral(literal) => {
                let split_owner_case = |symbol: SymbolHandle, case: &str| {
                    let name = literal.type_name.as_str();
                    let source_span = literal.type_name.source_span();
                    let owner = &name[..name.len() - case.len() - 2];
                    let mut case_span = source_span;
                    if case_span.span.end >= case.len() {
                        case_span.span.start = case_span.span.end - case.len();
                    }
                    (
                        Some((
                            DiagnosticName::new(owner, source_span),
                            DiagnosticName::new(case, case_span),
                        )),
                        symbol,
                    )
                };
                let (split_names, type_symbol) = if literal.case_name.is_some() {
                    let data_symbol =
                        top_level_symbol_for_source(symbols, SymbolKind::Data, &literal.type_name);
                    let resolved_symbol = if data_symbol.is_valid() {
                        data_symbol
                    } else {
                        aliases
                            .and_then(|aliases| {
                                crate::names::lookup::alias_data_carrier(
                                    symbols,
                                    aliases,
                                    literal.type_name.as_str(),
                                    literal.type_name.source_span(),
                                )
                            })
                            .unwrap_or_else(SymbolHandle::invalid)
                    };
                    (None, resolved_symbol)
                } else if let Ok(Some((symbol, case))) =
                    crate::names::constructor_type_through_aliases(
                        symbols,
                        aliases,
                        literal.type_name.as_str(),
                        literal.type_name.source_span(),
                    )
                {
                    match case {
                        Some(case) => split_owner_case(symbol, case),
                        None => (None, symbol),
                    }
                } else if let Ok(Some((symbol, case))) =
                    crate::names::lookup::constructor_case_owner_through_aliases(
                        symbols,
                        aliases,
                        literal.type_name.as_str(),
                        literal.type_name.source_span(),
                    )
                {
                    split_owner_case(symbol, case)
                } else {
                    (None, SymbolHandle::invalid())
                };
                let resolved_case_name = split_names
                    .as_ref()
                    .map(|(_, case_name)| case_name.as_str())
                    .or_else(|| literal.case_name.as_ref().map(DiagnosticName::as_str));
                let case_symbol = resolved_case_name.map(|case_name| {
                    if type_symbol.is_valid() {
                        child_symbol_by_kinds(
                            symbols,
                            type_symbol,
                            &[SymbolKind::Variant],
                            case_name,
                        )
                    } else {
                        SymbolHandle::invalid()
                    }
                });
                let header_needs_write = split_names.is_some()
                    || literal.type_symbol != type_symbol
                    || literal.case_symbol != case_symbol;
                (
                    literal.fields,
                    type_symbol,
                    case_symbol,
                    split_names,
                    header_needs_write,
                )
            }
            _ => return,
        };
    let fields = expression_table.struct_fields(fields_span);
    if !fields.is_empty() {
        let valid_case_symbol = case_symbol.filter(|case_symbol| case_symbol.is_valid());
        let type_is_non_trait =
            type_symbol.is_valid() && symbols.get(type_symbol).kind != SymbolKind::Trait;
        let mut field_updates = Vec::new();
        for (offset, field) in fields.iter().enumerate() {
            let qualifier_symbol = field
                .qualifier
                .as_ref()
                .map(|qualifier| top_level_symbol_for_source(symbols, SymbolKind::Trait, qualifier))
                .unwrap_or_else(SymbolHandle::invalid);
            let field_symbol = if field.qualifier.is_some() {
                // Qualified field labels (`Parent::op`) belong to operation records and
                // are resolved against the trait's inherited requirement closure once
                // trait inheritance links are bound.
                SymbolHandle::invalid()
            } else {
                let case_field = valid_case_symbol
                    .map(|case_symbol| {
                        child_symbol_by_kinds(
                            symbols,
                            case_symbol,
                            &[SymbolKind::Field],
                            field.name.as_str(),
                        )
                    })
                    .unwrap_or_else(SymbolHandle::invalid);
                if case_field.is_valid() {
                    case_field
                } else if type_is_non_trait {
                    child_symbol_by_kinds(
                        symbols,
                        type_symbol,
                        &[SymbolKind::Field],
                        field.name.as_str(),
                    )
                } else {
                    // Trait operation-record fields (direct and inherited) are resolved
                    // against the full inherited closure so short-name collisions across
                    // distinct origins are never masked by a direct child.
                    SymbolHandle::invalid()
                }
            };
            if field.qualifier_symbol != qualifier_symbol || field.field_symbol != field_symbol {
                field_updates.push((offset, qualifier_symbol, field_symbol));
            }
        }
        for (offset, qualifier_symbol, field_symbol) in field_updates {
            let field = expression_table.struct_fields(fields_span)[offset].clone();
            expression_table.set_struct_field_at_offset(
                fields_span,
                offset
                    .try_into()
                    .expect("struct literal field count overflow"),
                TableStructLiteralField {
                    qualifier_symbol,
                    field_symbol,
                    ..field
                },
            );
        }
    }
    if header_needs_write
        && let ExpressionNode::StructLiteral(literal) = expression_table.expression_mut(expression)
    {
        if let Some((owner_name, case_name)) = split_names {
            literal.type_name = owner_name;
            literal.case_name = Some(case_name);
        }
        literal.type_symbol = type_symbol;
        literal.case_symbol = case_symbol;
    }
}
