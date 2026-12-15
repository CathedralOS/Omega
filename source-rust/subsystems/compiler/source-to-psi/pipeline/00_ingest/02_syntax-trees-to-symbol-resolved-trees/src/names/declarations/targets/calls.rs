/*
    Calls select a source-visible declaration before the root builtin roster.
    A builtin is the receiverless default, not authority attached to a spelling:
    choosing it before an authored machine erased that machine's implementation
    and contracts during intrinsic normalization. Keep ambiguity distinct from
    absence so competing authored declarations cannot fall back to an intrinsic.
    The same callable family roster serves executable expressions, contracts,
    mathematical bodies and qualified namespaces. Selecting a mathematical
    declaration retains its identity; the calculus owns application formation.
*/

use crate::declaration_selection::BuildOperation;
use crate::source_symbols::{SymbolLookup, SymbolTable};
use std::borrow::Cow;
use symbols::{SymbolHandle, SymbolKind};

use crate::names::lookup::{
    call_target_for_attached_data, child_symbol_by_kinds, diagnostic_path_source_span,
    top_level_symbol_by_kinds, top_level_symbol_for_source,
};
/*
    Callable declaration identity is independent of executable or proof use.
    Formation later decides whether the selected declaration can satisfy the
    demanded role; resolution must retain mathematical targets there as well.
*/
pub(in crate::names) const SOURCE_CALL_KINDS: &[SymbolKind] = &[
    SymbolKind::Machine,
    SymbolKind::Operator,
    SymbolKind::Proposition,
    SymbolKind::MathematicalDefinition,
];

use crate::names::scopes::{BinderRole, MachineScope};
use crate::names::type_references::call_target_for_type_reference;
use crate::source_resolved::data::TypeParameterKind;
use crate::source_resolved::expression::StaticMachineArgument;
use crate::source_resolved::statement::Statement;

pub(in crate::names) fn resolve_call_target_symbol(
    machine: &MachineScope<'_>,
    parameters: &[crate::source_resolved::signature::StateParameter],
    has_receiver: bool,
    receiver_symbol: SymbolHandle,
    target: &crate::source_resolved::name::DiagnosticName,
    child_type_references: &arena::RetainedArena<crate::source_resolved::types::TypeReference>,
    symbols: &SymbolTable,
) -> SymbolHandle {
    if has_receiver && receiver_symbol.is_valid() {
        match symbols.get(receiver_symbol).kind {
            SymbolKind::Local => {
                let Some(mut reference) =
                    machine
                        .prior_statements
                        .iter()
                        .find_map(|statement| match statement {
                            Statement::LocalData(local) if local.symbol == receiver_symbol => {
                                Some(&local.type_reference)
                            }
                            _ => None,
                        })
                else {
                    return SymbolHandle::invalid();
                };
                loop {
                    use crate::source_resolved::types::TypeReference;
                    reference = match reference {
                        TypeReference::Reference(reference) => {
                            child_type_references.get(reference.referee)
                        }
                        TypeReference::Constrained(constrained) => {
                            child_type_references.get(constrained.base_type)
                        }
                        TypeReference::FixedArray(_) | TypeReference::Slice(_) => {
                            return SymbolHandle::invalid();
                        }
                        _ => break,
                    };
                }
                return call_target_for_type_reference(
                    machine,
                    symbols,
                    child_type_references,
                    reference,
                    target,
                );
            }
            SymbolKind::Field => {
                if let Some(field_type_reference) =
                    machine.field_type_reference(symbols, receiver_symbol)
                {
                    return call_target_for_type_reference(
                        machine,
                        symbols,
                        child_type_references,
                        field_type_reference,
                        target,
                    );
                }
                return SymbolHandle::invalid();
            }
            SymbolKind::Module => {
                /*
                    The same declaration the static pass selects. A child whose
                    stored name is only the leaf misses `machine kit::work`,
                    whose name is the qualified spelling and whose state is
                    `work`; asking that miss for `entry` was a third answer.
                */
                let qualified = format!(
                    "{}::{}",
                    symbols.display_path(receiver_symbol, "::"),
                    target.as_str()
                );
                let callable = symbols
                    .find_top_level_by_name_and_kinds_from_source(
                        &qualified,
                        SOURCE_CALL_KINDS,
                        target.source_span(),
                    )
                    .unwrap_or_else(SymbolHandle::invalid);
                return match symbols.get(callable).kind {
                    SymbolKind::Machine => machine_entry_symbol(symbols, callable, target.as_str()),
                    SymbolKind::Operator
                    | SymbolKind::Proposition
                    | SymbolKind::MathematicalDefinition => callable,
                    _ => SymbolHandle::invalid(),
                };
            }
            SymbolKind::TypeParameter => {
                // A typed static record keeps its Const binder. Select its
                // member from the exact declared schema just as for an ordinary
                // parameter; specialization supplies the record value later.
                if let Some(type_reference) = machine.type_parameters.iter().find_map(|parameter| {
                    if parameter.symbol != receiver_symbol {
                        return None;
                    }
                    match &parameter.kind {
                        TypeParameterKind::Const { type_reference } => Some(type_reference),
                        _ => None,
                    }
                }) {
                    return call_target_for_type_reference(
                        machine,
                        symbols,
                        child_type_references,
                        type_reference,
                        target,
                    );
                }
                return SymbolHandle::invalid();
            }
            SymbolKind::Parameter => {
                if let Some(parameter) = parameters
                    .iter()
                    .find(|parameter| parameter.symbol == receiver_symbol)
                {
                    let direct = call_target_for_type_reference(
                        machine,
                        symbols,
                        child_type_references,
                        &parameter.type_reference,
                        target,
                    );
                    if direct.is_valid() {
                        return direct;
                    }
                }
                return SymbolHandle::invalid();
            }
            SymbolKind::BuiltinType => {
                return child_symbol_by_kinds(
                    symbols,
                    receiver_symbol,
                    &[SymbolKind::BuiltinFunction],
                    target.as_str(),
                );
            }
            SymbolKind::Data => {
                let target_symbol = machine.attached_call_target(symbols, receiver_symbol, target);
                if target_symbol.is_valid() {
                    return target_symbol;
                }
                if let Some(operator) = symbols
                    .lookup_signature_free_top_level_from_source_matching(
                        &format!(
                            "{}::{}",
                            symbols.display_path(receiver_symbol, "::"),
                            target.as_str()
                        ),
                        &[SymbolKind::Operator],
                        target.source_span(),
                        |_| true,
                    )
                    .unique()
                {
                    return operator;
                }
                return SymbolHandle::invalid();
            }
            SymbolKind::Domain => {
                let owner = symbols.name(receiver_symbol);
                let direct = call_target_for_attached_data(
                    symbols,
                    owner,
                    target.as_str(),
                    target.source_span(),
                );
                if direct.is_valid() {
                    return direct;
                }
                if let Some((_, leaf)) = owner.rsplit_once("::") {
                    let leaf = call_target_for_attached_data(
                        symbols,
                        leaf,
                        target.as_str(),
                        target.source_span(),
                    );
                    if leaf.is_valid() {
                        return leaf;
                    }
                }
                return SymbolHandle::invalid();
            }
            SymbolKind::Machine => {
                if receiver_symbol == machine.symbol && machine.attached_data_symbol.is_valid() {
                    let target_symbol =
                        machine.attached_call_target(symbols, machine.attached_data_symbol, target);
                    if target_symbol.is_valid() {
                        return target_symbol;
                    }
                }
                return SymbolHandle::invalid();
            }
            SymbolKind::Trait => {
                return machine.lexical_requirements.select_in(
                    symbols,
                    receiver_symbol,
                    target.as_str(),
                );
            }
            SymbolKind::ConformanceParameter => {
                return child_symbol_by_kinds(
                    symbols,
                    receiver_symbol,
                    &[SymbolKind::State],
                    target.as_str(),
                );
            }
            _ => return SymbolHandle::invalid(),
        }
    }

    if has_receiver {
        return SymbolHandle::invalid();
    }

    let generic_owner = if symbols.get(machine.symbol).kind == SymbolKind::Variant {
        symbols.get(machine.symbol).parent
    } else {
        machine.symbol
    };
    let parameter_target = machine
        .type_parameters
        .iter()
        .find(|parameter| {
            parameter.name.as_str() == target.as_str()
                && matches!(
                    parameter.kind,
                    TypeParameterKind::Machine { .. } | TypeParameterKind::Proof { .. }
                )
        })
        .map(|parameter| parameter.symbol)
        .unwrap_or_else(|| {
            child_symbol_by_kinds(
                symbols,
                generic_owner,
                &[SymbolKind::MachineParameter],
                target.as_str(),
            )
        });
    if parameter_target.is_valid() {
        return parameter_target;
    }

    let proposition_parameter = child_symbol_by_kinds(
        symbols,
        generic_owner,
        &[SymbolKind::PropositionParameter],
        target.as_str(),
    );
    if proposition_parameter.is_valid() {
        return proposition_parameter;
    }

    match crate::names::lookup::lexical_declaration_lookup(
        symbols,
        machine.symbol,
        target.as_str(),
        &[SymbolKind::Machine],
    ) {
        SymbolLookup::Unique(declaration) => {
            machine_entry_symbol(symbols, declaration, target.as_str())
        }
        SymbolLookup::Ambiguous { .. } => SymbolHandle::invalid(),
        SymbolLookup::NotFound => match machine
            .lexical_requirements
            .lookup(symbols, target.as_str())
        {
            crate::names::scopes::RequirementLookup::Unique(requirement) => requirement,
            crate::names::scopes::RequirementLookup::Ambiguous => SymbolHandle::invalid(),
            crate::names::scopes::RequirementLookup::NotFound => {
                resolve_free_call_target_symbol(symbols, target)
            }
        },
    }
}

/*
    A visible authored callable shadows the outermost builtin. Ambiguity and
    a machine with no entry retain absence rather than selecting another kind.
*/
pub(in crate::names) fn resolve_free_call_target_symbol(
    symbols: &SymbolTable,
    target: &crate::source_resolved::name::DiagnosticName,
) -> SymbolHandle {
    match symbols.lookup_top_level_by_name_and_kinds_from_source_matching(
        target.as_str(),
        SOURCE_CALL_KINDS,
        target.source_span(),
        |_| true,
    ) {
        SymbolLookup::Unique(declaration) => {
            if symbols.get(declaration).kind == SymbolKind::Machine {
                machine_entry_symbol(symbols, declaration, target.as_str())
            } else {
                declaration
            }
        }
        SymbolLookup::Ambiguous { .. } => SymbolHandle::invalid(),
        SymbolLookup::NotFound => {
            top_level_symbol_by_kinds(symbols, &[SymbolKind::BuiltinFunction], target.as_str())
        }
    }
}

/*
    The entry-state symbol of the free top-level machine named `target`, or
    invalid. A free machine's implicit entry state is named `entry` (the parser
    generates the name); explicit `entry foo` states are matched by the call
    target name first.
*/
pub(in crate::names) fn resolve_free_machine_entry_state_symbol(
    symbols: &SymbolTable,
    target: &crate::source_resolved::name::DiagnosticName,
) -> SymbolHandle {
    let machine_symbol = top_level_symbol_for_source(symbols, SymbolKind::Machine, target);
    if !machine_symbol.is_valid() {
        return SymbolHandle::invalid();
    }

    machine_entry_symbol(symbols, machine_symbol, target.as_str())
}

pub(crate) fn machine_entry_symbol(
    symbols: &SymbolTable,
    machine_symbol: SymbolHandle,
    target: &str,
) -> SymbolHandle {
    crate::names::select_machine_entry(target, |name| {
        let state = child_symbol_by_kinds(symbols, machine_symbol, &[SymbolKind::State], name);
        state.is_valid().then_some(state)
    })
    .unwrap_or_else(SymbolHandle::invalid)
}

fn static_argument_path(path: &[crate::source_resolved::name::DiagnosticName]) -> Cow<'_, str> {
    let Some((target, owner)) = path.split_last() else {
        return Cow::Borrowed("");
    };
    if owner.is_empty() {
        return Cow::Borrowed(target.as_str());
    }
    let owner_bytes = owner
        .iter()
        .map(|member| member.as_str().len() + "::".len())
        .sum::<usize>();
    let mut spelling = String::with_capacity(owner_bytes + target.as_str().len());
    for member in owner {
        spelling.push_str(member.as_str());
        spelling.push_str("::");
    }
    spelling.push_str(target.as_str());
    Cow::Owned(spelling)
}

/*
    Resolve a compile-time static argument in the role of the binder it fills
    (`wiki/spec/language/modules.md#builtin-type-names`). A type binder reads
    a builtin or data type and a value binder reads a constant or named
    record; lexical binders and runtime subjects are the caller's, which
    knows their kinds.
    Otherwise the argument selects a declaration: a machine stands for its
    entry state (a free machine is spelled `work`, an attached one
    `Card::power`) and denotes no runtime value. Lookup never tries both
    roles to choose one: a spelling that is both a constant and a type
    selects nothing when the binder's role is unknown.
*/
pub(in crate::names) fn resolve_static_machine_argument_symbol(
    symbols: &SymbolTable,
    machine_symbol: SymbolHandle,
    path: &[crate::source_resolved::name::DiagnosticName],
    role: BinderRole,
) -> SymbolHandle {
    let Some((target, owner)) = path.split_last() else {
        return SymbolHandle::invalid();
    };
    let reference = diagnostic_path_source_span(path);
    let rendered = static_argument_path(path);
    let top_level = |kinds: &[SymbolKind]| {
        symbols
            .find_top_level_by_name_and_kinds_from_source(rendered.as_ref(), kinds, reference)
            .unwrap_or_else(SymbolHandle::invalid)
    };
    match role {
        BinderRole::Type => return top_level(&[SymbolKind::BuiltinType, SymbolKind::Data]),
        BinderRole::Value => {
            let named = top_level(&[
                SymbolKind::Const,
                SymbolKind::Conformance,
                SymbolKind::Trait,
            ]);
            if named.is_valid() || owner.is_empty() {
                return named;
            }
            let owner_end = rendered.len() - target.as_str().len() - "::".len();
            let Some(data) = symbols.find_top_level_by_name_and_kinds_from_source(
                &rendered[..owner_end],
                &[SymbolKind::Data],
                diagnostic_path_source_span(owner),
            ) else {
                return SymbolHandle::invalid();
            };
            return child_symbol_by_kinds(symbols, data, &[SymbolKind::Variant], target.as_str());
        }
        BinderRole::Implementation => {
            if owner.is_empty() {
                let binding = child_symbol_by_kinds(
                    symbols,
                    machine_symbol,
                    &[SymbolKind::ConformanceParameter],
                    target.as_str(),
                );
                if binding.is_valid() {
                    return binding;
                }
            }
            return top_level(&[
                SymbolKind::Conformance,
                SymbolKind::Trait,
                SymbolKind::Const,
            ]);
        }
        BinderRole::Callable => {
            if owner.is_empty() {
                let binding = child_symbol_by_kinds(
                    symbols,
                    machine_symbol,
                    &[SymbolKind::MachineParameter],
                    target.as_str(),
                );
                if binding.is_valid() {
                    return binding;
                }
                let local_machine = match crate::names::lookup::lexical_declaration_lookup(
                    symbols,
                    machine_symbol,
                    target.as_str(),
                    &[SymbolKind::Machine],
                ) {
                    SymbolLookup::Unique(declaration) => {
                        machine_entry_symbol(symbols, declaration, target.as_str())
                    }
                    SymbolLookup::Ambiguous { .. } => return SymbolHandle::invalid(),
                    SymbolLookup::NotFound => {
                        resolve_free_machine_entry_state_symbol(symbols, target)
                    }
                };
                if local_machine.is_valid() {
                    return local_machine;
                }
                return top_level(&[SymbolKind::Const]);
            }
            let machine = top_level(&[SymbolKind::Machine]);
            return if machine.is_valid() {
                machine_entry_symbol(symbols, machine, target.as_str())
            } else {
                top_level(&[SymbolKind::Const])
            };
        }
        BinderRole::Declaration => {}
    }
    if owner.is_empty() {
        for kind in [
            SymbolKind::TypeParameter,
            SymbolKind::MachineParameter,
            SymbolKind::ConformanceParameter,
        ] {
            let binding = child_symbol_by_kinds(symbols, machine_symbol, &[kind], target.as_str());
            if binding.is_valid() {
                return binding;
            }
        }
    }
    let conformance = top_level(&[SymbolKind::Conformance]);
    if conformance.is_valid() {
        return conformance;
    }
    match (
        top_level(&[SymbolKind::Const]),
        top_level(&[SymbolKind::BuiltinType, SymbolKind::Data]),
    ) {
        (constant, concrete_type) if constant.is_valid() && concrete_type.is_valid() => {
            return SymbolHandle::invalid();
        }
        (constant, _) if constant.is_valid() => return constant,
        (_, concrete_type) if concrete_type.is_valid() => return concrete_type,
        _ => {}
    }
    if owner.is_empty() {
        let local_machine = match crate::names::lookup::lexical_declaration_lookup(
            symbols,
            machine_symbol,
            target.as_str(),
            &[SymbolKind::Machine],
        ) {
            SymbolLookup::Unique(declaration) => {
                machine_entry_symbol(symbols, declaration, target.as_str())
            }
            SymbolLookup::Ambiguous { .. } => return SymbolHandle::invalid(),
            SymbolLookup::NotFound => resolve_free_machine_entry_state_symbol(symbols, target),
        };
        if local_machine.is_valid() {
            return local_machine;
        }
        return top_level(&[SymbolKind::Trait]);
    }
    let machine = top_level(&[SymbolKind::Machine]);
    if machine.is_valid() {
        return machine_entry_symbol(symbols, machine, target.as_str());
    }
    top_level(&[SymbolKind::Trait])
}

/*
    Stamp one static argument and every declaration-owned nested application.
    Nested application slots may be types, consts, or machines, so they use the
    proof-static resolver; their final category is checked against the selected
    declaration's own telescope after typed lowering.
*/
pub(in crate::names) fn assign_static_argument_symbols(
    symbols: &SymbolTable,
    scope_symbol: SymbolHandle,
    lexical_parameters: &[crate::source_resolved::data::TypeParameter],
    argument: &mut StaticMachineArgument,
    proof_static: bool,
) {
    assign_static_argument_symbol(
        symbols,
        scope_symbol,
        lexical_parameters,
        argument,
        proof_static,
    );
    if let Some(application) = &mut argument.application {
        for nested in &mut application.arguments {
            assign_static_argument_symbols(symbols, scope_symbol, lexical_parameters, nested, true);
        }
    }
}

/// Bind one static operand in its exact lexical telescope. Context owners
/// that also resolve structural type references walk their own typed operand
/// graph; the ordinary recursive walker uses the same binding operation.
/// A projection `TERM.member` names the constant `TERM` when one is in
/// scope; a call in a body may instead name a local or formal
/// (`assign_projected_value_symbol`). The receiving reader decides what
/// the projection may cite.
fn projected_constant(
    symbols: &SymbolTable,
    scope_symbol: SymbolHandle,
    argument: &mut StaticMachineArgument,
) {
    if argument.type_reference.is_valid() || argument.const_literal.is_some() {
        return;
    }
    let Some(projection) = &mut argument.evidence_projection else {
        return;
    };
    let term = resolve_static_machine_argument_symbol(
        symbols,
        scope_symbol,
        std::slice::from_ref(&projection.term),
        BinderRole::Value,
    );
    projection.term_symbol = if term.is_valid() && symbols.get(term).kind == SymbolKind::Const {
        term
    } else {
        SymbolHandle::invalid()
    };
}

pub(in crate::names) fn assign_static_argument_symbol(
    symbols: &SymbolTable,
    scope_symbol: SymbolHandle,
    lexical_parameters: &[crate::source_resolved::data::TypeParameter],
    argument: &mut StaticMachineArgument,
    proof_static: bool,
) {
    if argument.type_reference.is_valid()
        || argument.evidence_projection.is_some()
        || argument.const_literal.is_some()
    {
        argument.symbol = SymbolHandle::invalid();
        projected_constant(symbols, scope_symbol, argument);
    } else if let [name] = argument.path.as_ref()
        && let Some(parameter) = lexical_parameters
            .iter()
            .find(|parameter| parameter.name == *name)
    {
        argument.symbol = parameter.symbol;
    } else {
        argument.symbol = if proof_static {
            resolve_proposition_binder_argument_symbol(symbols, scope_symbol, &argument.path)
        } else {
            resolve_static_machine_argument_symbol(
                symbols,
                scope_symbol,
                &argument.path,
                BinderRole::Declaration,
            )
        };
    }
}

/*
    Read one static argument of a call in the role of the binder it fills.
    A type binder reads a type binder in scope, then a builtin or data type.
    A value binder reads a value binder in scope, then a parameter or local
    of `subjects` (the enclosing state, or invalid where no runtime value is
    in scope), then a constant or named record. A binding of the other
    role is never consulted: `const u16` cannot stand for the type `u16`,
    and the type never stands in for a missing value.
*/
fn assign_role_argument_symbol(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    subjects: SymbolHandle,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    argument: &mut StaticMachineArgument,
    role: BinderRole,
) {
    if argument.type_reference.is_valid()
        || argument.evidence_projection.is_some()
        || argument.const_literal.is_some()
    {
        argument.symbol = SymbolHandle::invalid();
        if argument.type_reference.is_valid()
            && matches!(role, BinderRole::Callable | BinderRole::Implementation)
            && let crate::source_resolved::types::TypeReference::Named { symbol, name, .. } =
                child_type_references.get_mut(argument.type_reference)
        {
            let selected = crate::names::type_references::resolve_non_value_slot_argument(
                symbols,
                machine.symbol,
                machine.type_parameters,
                role,
                name,
            );
            if selected.is_valid() {
                *symbol = selected;
            }
        }
        projected_constant(symbols, machine.symbol, argument);
        if matches!(role, BinderRole::Callable | BinderRole::Implementation) {
            assign_projected_value_symbol(symbols, machine, subjects, argument);
        }
    } else {
        let effective_role = if role == BinderRole::Callable
            && argument
                .application
                .as_ref()
                .is_some_and(|application| application.member.is_valid())
        {
            BinderRole::Implementation
        } else {
            role
        };
        let name = match argument.path.as_ref() {
            [name] => Some(name),
            _ => None,
        };
        let binder = name.and_then(|name| {
            machine.type_parameters.iter().find(|parameter| {
                parameter.name == *name
                    && match effective_role {
                        BinderRole::Type => {
                            crate::names::type_references::introduces_type(symbols, &parameter.kind)
                        }
                        BinderRole::Value => matches!(
                            parameter.kind,
                            TypeParameterKind::Const { .. }
                                | TypeParameterKind::Value { .. }
                                | TypeParameterKind::Implementation
                        ),
                        BinderRole::Implementation => matches!(
                            parameter.kind,
                            TypeParameterKind::Implementation | TypeParameterKind::Const { .. }
                        ),
                        BinderRole::Callable => matches!(
                            parameter.kind,
                            TypeParameterKind::Machine { .. } | TypeParameterKind::Proof { .. }
                        ),
                        BinderRole::Declaration => true,
                    }
            })
        });
        argument.symbol = match binder {
            Some(binder) => binder.symbol,
            None => {
                let subject = match (effective_role, name) {
                    (BinderRole::Value, Some(name))
                        if subjects.is_valid() && argument.application.is_none() =>
                    {
                        child_symbol_by_kinds(
                            symbols,
                            subjects,
                            &[SymbolKind::Parameter, SymbolKind::Local],
                            name.as_str(),
                        )
                    }
                    _ => SymbolHandle::invalid(),
                };
                if subject.is_valid() {
                    subject
                } else {
                    resolve_static_machine_argument_symbol(
                        symbols,
                        machine.symbol,
                        &argument.path,
                        effective_role,
                    )
                }
            }
        };
    }
    if let Some(application) = &mut argument.application {
        for nested in &mut application.arguments {
            assign_static_argument_symbols(
                symbols,
                machine.symbol,
                machine.type_parameters,
                nested,
                true,
            );
        }
    }
}

/*
    Stamp one static argument of a call whose target is already selected:
    an argument filling a type or value binder reads in that role, and any
    other (a machine, implementation or proposition binder, a target whose
    telescope is unknown here, or a proof-position target) selects a
    declaration. `subjects` is the state whose runtime values a value
    argument may name, including the owning contract's explicit parameters.
*/
#[allow(clippy::too_many_arguments)]
pub(in crate::names) fn assign_call_static_argument_symbol(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    subjects: SymbolHandle,
    expressions: &mut crate::source_resolved::expression::ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    target_symbol: SymbolHandle,
    position: usize,
    argument: &mut StaticMachineArgument,
) {
    let proof_static = proof_static_call_target(symbols, target_symbol);
    let role = if proof_static {
        BinderRole::Declaration
    } else {
        machine.binder_roles.role(symbols, target_symbol, position)
    };
    if role == BinderRole::Value
        && assign_projected_value_symbol(symbols, machine, subjects, argument)
        && let Some(field) = argument.evidence_projection.take()
    {
        let value = projected_field_expression(symbols, machine, subjects, expressions, *field);
        argument.type_reference = child_type_references.insert(value);
        return;
    }
    if role != BinderRole::Declaration {
        assign_role_argument_symbol(
            symbols,
            machine,
            subjects,
            child_type_references,
            argument,
            role,
        );
        return;
    }
    assign_static_argument_symbols(
        symbols,
        machine.symbol,
        machine.type_parameters,
        argument,
        proof_static,
    );
    assign_projected_value_symbol(symbols, machine, subjects, argument);
    if !proof_static {
        assign_runtime_subject_argument_symbol(symbols, subjects, argument);
    }
}

/// Once a value binder selects a caller's record, resolve its field as an
/// ordinary member read so typing and specialization retain the whole operand.
fn projected_field_expression(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    subjects: SymbolHandle,
    expressions: &mut crate::source_resolved::expression::ExpressionTable,
    field: crate::source_resolved::expression::EvidenceProjection,
) -> crate::source_resolved::types::TypeReference {
    use crate::source_resolved::expression::{
        ExpressionNode, TableMemberExpression, TableNamePath,
    };
    use crate::source_resolved::types::{ConstExpressionTypeReference, TypeReference};
    let start = field.term.source_span();
    let end = field.member.source_span();
    let mut members = arena::HandleSpan::empty();
    expressions.push_name_path_member(&mut members, field.term);
    let member_symbols = expressions.reserve_name_path_member_symbols(1);
    expressions.set_name_path_member_symbol_at_offset(member_symbols, 0, field.term_symbol);
    let receiver = expressions.insert(ExpressionNode::Name(TableNamePath::new(
        members,
        member_symbols,
        field.term_symbol,
        field.term_symbol,
    )));
    expressions.set_source_span(receiver, start);
    let value = expressions.insert(ExpressionNode::Member(TableMemberExpression {
        receiver,
        member_symbol: SymbolHandle::invalid(),
        qualifier: None,
        qualifier_symbol: SymbolHandle::invalid(),
        member: field.member.clone(),
        position: None,
        case_variant: None,
    }));
    expressions.set_source_span(
        value,
        source_text::SourceSpan::new(
            start.source_id,
            source_text::Span::new(start.span.start, end.span.end),
        ),
    );
    crate::names::expressions::assign_member_symbol(
        symbols,
        machine,
        subjects,
        expressions,
        receiver,
        &field.member,
        value,
    );
    TypeReference::ConstExpression(ConstExpressionTypeReference {
        lexical_owner: machine.symbol,
        ..ConstExpressionTypeReference::new(value)
    })
}

/*
    `term.member` names a value of the call's own body before any
    constant of that name, as an ordinary value would: a local already in
    the lexical frontier, else a formal of the owning state. The receiving
    reader decides whether that value has one possible selection.
*/
fn assign_projected_value_symbol(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    subjects: SymbolHandle,
    argument: &mut StaticMachineArgument,
) -> bool {
    let Some(projection) = &mut argument.evidence_projection else {
        return false;
    };
    let name = projection.term.as_str();
    let value = machine
        .prior_statements
        .iter()
        .rev()
        .find_map(|statement| match statement {
            crate::source_resolved::statement::Statement::LocalData(local)
                if local.name.as_str() == name =>
            {
                Some(local.symbol)
            }
            _ => None,
        })
        .unwrap_or_else(|| {
            if subjects.is_valid() {
                child_symbol_by_kinds(symbols, subjects, &[SymbolKind::Parameter], name)
            } else {
                SymbolHandle::invalid()
            }
        });
    if value.is_valid() {
        projection.term_symbol = value;
    }
    value.is_valid()
}

/*
    Stamp one single-segment static argument naming a value-scope subject: a
    state parameter or a `let` local of the enclosing state. Runtime-capable
    `Value` binders accept such subjects as ordinary runtime arguments, so the
    name resolves like an executable `Name` instead of remaining an unresolved
    declaration selection. This runs only after the declaration resolver above
    has failed: a same-named declaration keeps its static identity.
*/
pub(in crate::names) fn assign_runtime_subject_argument_symbol(
    symbols: &SymbolTable,
    state_symbol: SymbolHandle,
    argument: &mut StaticMachineArgument,
) {
    if argument.type_reference.is_valid()
        || argument.symbol.is_valid()
        || argument.application.is_some()
        || argument.evidence_projection.is_some()
        || argument.const_literal.is_some()
        || !state_symbol.is_valid()
    {
        return;
    }
    let [name] = argument.path.as_ref() else {
        return;
    };
    argument.symbol = child_symbol_by_kinds(
        symbols,
        state_symbol,
        &[SymbolKind::Parameter, SymbolKind::Local],
        name.as_str(),
    );
}

/*
    Whether a call target names a proof-position declaration: propositions,
    their binders, and mathematical definitions take proof-static operands
    rather than executable static-machine arguments.
*/
pub(in crate::names) fn proof_static_call_target(
    symbols: &SymbolTable,
    target_symbol: SymbolHandle,
) -> bool {
    target_symbol.is_valid()
        && matches!(
            symbols.get(target_symbol).kind,
            SymbolKind::Proposition
                | SymbolKind::PropositionParameter
                | SymbolKind::MathematicalDefinition
        )
}

/*
    Route every machine argument of one call through the operand route its
    already-selected target implies: build-operation operands take their own
    exact declaration resolvers, and the rest read by the role of the binder
    they fill (`assign_call_static_argument_symbol`). Body expression calls
    and statement calls share this one owner.
*/
#[allow(clippy::too_many_arguments)]
pub(in crate::names) fn assign_call_machine_argument_symbols(
    symbols: &SymbolTable,
    machine: &crate::names::scopes::MachineScope<'_>,
    state_symbol: SymbolHandle,
    expressions: &mut crate::source_resolved::expression::ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    target: &crate::source_resolved::name::DiagnosticName,
    target_symbol: SymbolHandle,
    has_receiver: bool,
    machine_arguments: &mut [StaticMachineArgument],
) {
    if machine_arguments.is_empty() {
        return;
    }
    let operand_route = build_operand_route(symbols, target, target_symbol);
    let layout_query = language_core::data_layout_queries::is_data_layout_query_spelling(
        target.as_str(),
        target_symbol.is_valid(),
        has_receiver,
    );
    for (index, argument) in machine_arguments.iter_mut().enumerate() {
        match operand_route {
            Some(BuildOperation::ProviderReadiness | BuildOperation::ServiceDescription)
                if index == 0 =>
            {
                let mut application = argument.application.take();
                assign_provider_selection_argument_symbol(symbols, argument, true);
                if let Some(application) = &mut application {
                    for operand in &mut application.arguments {
                        assign_static_argument_symbols(
                            symbols,
                            machine.symbol,
                            machine.type_parameters,
                            operand,
                            true,
                        );
                    }
                }
                argument.application = application;
            }
            Some(BuildOperation::TestGroupRegistration) => {
                assign_build_requirement_argument_symbol(symbols, argument);
            }
            Some(BuildOperation::RepresentationSelection) => {
                assign_representation_selection_argument_symbol(symbols, argument, index == 0);
            }
            Some(operation) => assign_provider_selection_argument_symbol(
                symbols,
                argument,
                matches!(
                    operation,
                    BuildOperation::ProviderSelection
                        | BuildOperation::ProviderExport
                        | BuildOperation::ProviderReadiness
                        | BuildOperation::BoundaryAcceptance
                ) && index == 0,
            ),
            None if layout_query && index == 0 => {
                assign_role_argument_symbol(
                    symbols,
                    machine,
                    state_symbol,
                    child_type_references,
                    argument,
                    BinderRole::Type,
                );
                if !argument.symbol.is_valid() && !argument.path.is_empty() {
                    // Retain a wrong-kind declaration for the query's diagnostic.
                    let declaration = resolve_static_machine_argument_symbol(
                        symbols,
                        machine.symbol,
                        &argument.path,
                        BinderRole::Declaration,
                    );
                    if declaration.is_valid()
                        && symbols.get(declaration).kind != SymbolKind::TypeParameter
                    {
                        argument.symbol = declaration;
                    }
                }
            }
            None => assign_call_static_argument_symbol(
                symbols,
                machine,
                state_symbol,
                expressions,
                child_type_references,
                target_symbol,
                index,
                argument,
            ),
        }
    }
}

// Module calls are normalized before their operands are bound. A
// qualified Build call still uses the declaration roles of its operation.
fn build_operand_route(
    symbols: &SymbolTable,
    target: &crate::source_resolved::name::DiagnosticName,
    target_symbol: SymbolHandle,
) -> Option<BuildOperation> {
    if target_symbol.is_valid() {
        return None;
    }
    let spelling = target.as_str();
    let (qualifier, operation) = spelling
        .rsplit_once("::")
        .map_or((None, spelling), |(qualifier, name)| {
            (Some(qualifier), name)
        });
    let operation = BuildOperation::from_call_target(operation)
        .filter(|operation| operation.has_designated_operands())?;
    if let Some(qualifier) = qualifier {
        let namespace = symbols.find_top_level_by_name_and_kinds_from_source(
            qualifier,
            &[SymbolKind::Module],
            target.source_span(),
        )?;
        if symbols.name(namespace) != "Build" || !symbols.is_build_prelude_symbol(namespace) {
            return None;
        }
    }
    Some(operation)
}

/*
    A bound selection argument (already carrying a type reference, evidence,
    const, or application payload) takes no symbol; unbound ones borrow a
    single-segment spelling or render their qualified path for name resolution.
*/
fn selection_argument_rendered_path(argument: &StaticMachineArgument) -> Option<Cow<'_, str>> {
    if argument.type_reference.is_valid()
        || argument.evidence_projection.is_some()
        || argument.const_literal.is_some()
        || argument.application.is_some()
    {
        return None;
    }
    Some(static_argument_path(&argument.path))
}

/*
    Build operands follow ordinary name resolution (modules spec,
    "Resolution"): a unique source-scoped answer wins, and an ambiguous one
    refuses instead of letting root-roster order choose. Only a qualified
    member path the top-level lookup cannot answer, such as a requirement
    `Clock::now` beneath its boundary trait, walks to a descendant. That walk
    starts from every same-named root declaration the reference's file may
    select (its own, its module's, or one it imported), and two such
    starting points that both reach a matching member are ambiguous too.
*/
fn selection_symbol(
    symbols: &SymbolTable,
    argument: &StaticMachineArgument,
    kinds: &[SymbolKind],
    lookup: SymbolLookup,
) -> SymbolHandle {
    match lookup {
        SymbolLookup::Unique(symbol) => symbol,
        SymbolLookup::Ambiguous { .. } => SymbolHandle::invalid(),
        SymbolLookup::NotFound => descendant_selection_symbol(symbols, argument, kinds),
    }
}

fn descendant_selection_symbol(
    symbols: &SymbolTable,
    argument: &StaticMachineArgument,
    kinds: &[SymbolKind],
) -> SymbolHandle {
    let (Some(head), Some(member)) = (argument.path.first(), argument.path.last()) else {
        return SymbolHandle::invalid();
    };
    if argument.path.len() < 2 {
        return SymbolHandle::invalid();
    }
    let reference = member.source_span();
    let head_reference = head.source_span();
    let mut found = symbols
        .top_level_candidates_from_source(
            head.as_str(),
            &[
                SymbolKind::Data,
                SymbolKind::Machine,
                SymbolKind::Trait,
                SymbolKind::Conformance,
                SymbolKind::TypeAlias,
                SymbolKind::Module,
            ],
            head_reference,
        )
        .into_iter()
        .filter_map(|root| {
            symbols.find_descendant_by_path(
                root,
                argument.path.iter().skip(1).map(|name| name.as_str()),
            )
        })
        .filter(|symbol| kinds.contains(&symbols.get(*symbol).kind))
        .filter(|symbol| symbols.source_reference_can_see_symbol(reference, *symbol));
    let Some(first) = found.next() else {
        return SymbolHandle::invalid();
    };
    if found.any(|other| other != first) {
        return SymbolHandle::invalid();
    }
    first
}

/*
    Resolve a provider-selection operand as an exact declaration, not an
    executable static machine. The subject may name a boundary trait, top-level
    requirement or operator family; the provider may name data or a named map.
    Both lexical and qualified resolution preserve that declaration category.
    Harvesting validates the resolved declaration after typed lowering.
*/
pub(in crate::names) fn assign_provider_selection_argument_symbol(
    symbols: &SymbolTable,
    argument: &mut StaticMachineArgument,
    allow_operator_family: bool,
) {
    let kinds: &[SymbolKind] = if allow_operator_family {
        &[
            SymbolKind::Trait,
            SymbolKind::Machine,
            SymbolKind::Operator,
            SymbolKind::Data,
            SymbolKind::BuiltinType,
        ]
    } else {
        &[
            SymbolKind::Trait,
            SymbolKind::Operator,
            SymbolKind::Data,
            SymbolKind::Conformance,
            SymbolKind::BuiltinType,
        ]
    };
    let selected = {
        let Some(rendered) = selection_argument_rendered_path(argument) else {
            argument.symbol = SymbolHandle::invalid();
            return;
        };
        let Some(name) = argument.path.last() else {
            drop(rendered);
            argument.symbol = SymbolHandle::invalid();
            return;
        };
        let reference = name.source_span();
        let lookup = symbols.lookup_top_level_by_name_and_kinds_from_source_matching(
            rendered.as_ref(),
            kinds,
            reference,
            |_| true,
        );
        // An overloaded operator family is several same-path declarations;
        // its own resolver decides whether they form one family.
        let family = (allow_operator_family && !matches!(lookup, SymbolLookup::Unique(_)))
            .then(|| {
                symbols.find_top_level_declaration_or_operator_family_from_source(
                    rendered.as_ref(),
                    kinds,
                    reference,
                )
            })
            .flatten();
        match family {
            Some(family) => family,
            None => selection_symbol(symbols, argument, kinds, lookup),
        }
    };
    argument.symbol = selected;
}

/*
    A test group names its exact requirement and may supply an adapter.
    Both operands use the Build occurrence’s visibility.
*/
pub(in crate::names) fn assign_build_requirement_argument_symbol(
    symbols: &SymbolTable,
    argument: &mut StaticMachineArgument,
) {
    let kinds = &[SymbolKind::State, SymbolKind::Machine];
    let selected = {
        let Some(rendered) = selection_argument_rendered_path(argument) else {
            argument.symbol = SymbolHandle::invalid();
            return;
        };
        let Some(name) = argument.path.last() else {
            drop(rendered);
            argument.symbol = SymbolHandle::invalid();
            return;
        };
        let lookup = symbols.lookup_top_level_by_name_and_kinds_from_source_matching(
            rendered.as_ref(),
            kinds,
            name.source_span(),
            |_| true,
        );
        selection_symbol(symbols, argument, kinds, lookup)
    };
    argument.symbol = selected;
}

/*
    Resolve `Build::select_representation` arguments as declaration identity,
    not as executable static machines.
*/
pub(in crate::names) fn assign_representation_selection_argument_symbol(
    symbols: &SymbolTable,
    argument: &mut StaticMachineArgument,
    opaque_argument: bool,
) {
    let kinds = if opaque_argument {
        &[SymbolKind::Data][..]
    } else {
        &[SymbolKind::Conformance][..]
    };
    let selected = {
        let Some(rendered) = selection_argument_rendered_path(argument) else {
            argument.symbol = SymbolHandle::invalid();
            return;
        };
        let Some(name) = argument.path.last() else {
            drop(rendered);
            argument.symbol = SymbolHandle::invalid();
            return;
        };
        let candidates = symbols
            .symbols()
            .nodes()
            .iter()
            .filter(|(_, node)| kinds.contains(&node.kind))
            .map(|(handle, _)| (handle, true))
            .collect::<Vec<_>>();
        symbols
            .find_product_declaration_from_source(rendered.as_ref(), name.source_span(), candidates)
            .unwrap_or_else(SymbolHandle::invalid)
    };
    argument.symbol = selected;
}

/*
    Resolve a proof-static proposition-family binder argument. Unlike an
    executable call's machine selection, proposition arguments may name a
    lexical type/const binder, a concrete type, or a machine identity. The
    proposition declaration's typed telescope performs the final category
    check.
*/
pub(in crate::names) fn resolve_proposition_binder_argument_symbol(
    symbols: &SymbolTable,
    scope_symbol: SymbolHandle,
    path: &[crate::source_resolved::name::DiagnosticName],
) -> SymbolHandle {
    let [target] = path else {
        return resolve_static_machine_argument_symbol(
            symbols,
            scope_symbol,
            path,
            BinderRole::Declaration,
        );
    };
    let mut lexical_scope = scope_symbol;
    while lexical_scope.is_valid() {
        let lexical = child_symbol_by_kinds(
            symbols,
            lexical_scope,
            &[
                SymbolKind::TypeParameter,
                SymbolKind::MachineParameter,
                SymbolKind::PropositionMachineParameter,
            ],
            target.as_str(),
        );
        if lexical.is_valid() {
            return lexical;
        }
        lexical_scope = symbols.get(lexical_scope).parent;
    }
    let concrete_type = symbols
        .find_top_level_by_name_and_kinds_from_source(
            target.as_str(),
            &[SymbolKind::BuiltinType, SymbolKind::Data],
            target.source_span(),
        )
        .unwrap_or_else(SymbolHandle::invalid);
    if concrete_type.is_valid() {
        return concrete_type;
    }
    resolve_static_machine_argument_symbol(symbols, scope_symbol, path, BinderRole::Declaration)
}
