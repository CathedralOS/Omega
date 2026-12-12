use crate::source_resolved as resolved;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, ExpressionTable};
use resolved::types::TypeReference;
use symbols::{SymbolHandle, SymbolKind};

pub(crate) fn declared_call_state(
    program: &resolved::SymbolResolvedTrees,
    target: SymbolHandle,
) -> Option<&resolved::state::State> {
    if !target.is_valid() {
        return None;
    }
    let sym = program.symbols.get(target);
    if sym.kind != SymbolKind::State {
        return None;
    }
    if let Some(machine) = program.machine(sym.parent) {
        return program
            .machine_state_handles(machine.states)
            .iter()
            .map(|handle| program.machine_state(*handle))
            .find(|state| state.symbol == target);
    }
    program
        .tables
        .declarations
        .machine_states
        .iter()
        .find(|(_, state)| state.symbol == target)
        .map(|(_, state)| state)
}

pub(crate) fn declared_call_return(
    program: &resolved::SymbolResolvedTrees,
    target: SymbolHandle,
) -> Option<&TypeReference> {
    if !target.is_valid() {
        return None;
    }
    let sym = program.symbols.get(target);
    match sym.kind {
        SymbolKind::State => declared_call_state(program, target)
            .and_then(|state| state.return_type.as_ref())
            .or_else(|| {
                if let Some(definition) = program.trait_definition(sym.parent) {
                    return program
                        .trait_machine_signatures(definition.machines)
                        .iter()
                        .find(|signature| signature.symbol == target)
                        .and_then(|signature| signature.return_type.as_ref());
                }
                program.traits.iter().find_map(|definition| {
                    program
                        .trait_machine_signatures(definition.machines)
                        .iter()
                        .find(|signature| signature.symbol == target)
                        .and_then(|signature| signature.return_type.as_ref())
                })
            }),
        _ => machine_parameter_return(program, target),
    }
}

/// A call through a static machine parameter (`<P: machine(..) -> R>`)
/// returns the result its structural contract declares.
fn machine_parameter_return(
    program: &resolved::SymbolResolvedTrees,
    target: SymbolHandle,
) -> Option<&TypeReference> {
    let owner = program.machine(program.symbols.get(target).parent)?;
    let parameter = program
        .machine_type_parameters(owner)
        .iter()
        .find(|parameter| parameter.symbol == target)?;
    let resolved::data::TypeParameterKind::Machine { contract } = &parameter.kind else {
        return None;
    };
    contract.structural()?.return_type.as_ref()
}

pub(crate) fn declared_call_type_parameters(
    program: &resolved::SymbolResolvedTrees,
    target: SymbolHandle,
) -> &[resolved::data::TypeParameter] {
    if !target.is_valid() {
        return &[];
    }
    match program.symbols.get(target).kind {
        SymbolKind::State => program
            .machine(program.symbols.get(target).parent)
            .map(|machine| program.machine_type_parameters(machine))
            .unwrap_or_default(),
        _ => &[],
    }
}

pub(crate) fn declared_call_parameters(
    program: &resolved::SymbolResolvedTrees,
    target: SymbolHandle,
) -> &[resolved::signature::StateParameter] {
    if !target.is_valid() {
        return &[];
    }
    match program.symbols.get(target).kind {
        SymbolKind::State => declared_call_state(program, target)
            .map(|state| program.state_parameters(state.parameters))
            .unwrap_or_default(),
        _ => &[],
    }
}

/// The type a receiver's members come from. A transparent alias
/// (`CLayout<Record>`) names the same type as its substituted expansion
/// (generics.md, "Transparent type aliases"), so its fields are the
/// expansion's fields.
pub(crate) fn peel<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    mut reference: &'program TypeReference,
) -> &'program TypeReference {
    loop {
        reference = match reference {
            TypeReference::Reference(reference) => program.child_type_reference(reference.referee),
            TypeReference::Constrained(reference) => {
                program.child_type_reference(reference.base_type)
            }
            TypeReference::AliasUse { expansion, .. } => expansion,
            _ => return reference,
        };
    }
}

pub(crate) fn computed_receiver_method_target(
    program: &resolved::SymbolResolvedTrees,
    expressions: &ExpressionTable,
    mut receiver: ExpressionHandle,
    target: &resolved::name::DiagnosticName,
) -> SymbolHandle {
    let mut resolve = || {
        // Walk the projection chain in one pass, keeping up to 4 projections on
        // the stack and spilling to the heap only for deeper chains.
        let mut inline_projections = [None; 4];
        let mut inline_count = 0usize;
        let mut spilled_projections = Vec::new();
        let call = loop {
            receiver = match expressions.expression(receiver) {
                node @ ExpressionNode::Member(member) => {
                    if inline_count < inline_projections.len() {
                        inline_projections[inline_count] = Some(node);
                        inline_count += 1;
                    } else {
                        spilled_projections.push(node);
                    }
                    member.receiver
                }
                node @ ExpressionNode::Indexed(indexed) => {
                    if inline_count < inline_projections.len() {
                        inline_projections[inline_count] = Some(node);
                        inline_count += 1;
                    } else {
                        spilled_projections.push(node);
                    }
                    indexed.collection
                }
                ExpressionNode::Borrow(borrow) => borrow.target,
                ExpressionNode::Call(call) => break call,
                _ => return None,
            };
        };
        let state = declared_call_state(program, call.target_symbol)?;
        let owner = program.symbols.get(state.symbol).parent;
        let producer = program.machine(owner)?;
        if call.receiver.is_valid() != producer.attached_data.is_some() {
            return None;
        }
        let mut reference = state.return_type.as_ref()?;
        let projections = spilled_projections.into_iter().rev().chain(
            inline_projections[..inline_count]
                .iter()
                .rev()
                .flatten()
                .copied(),
        );
        for projection in projections {
            reference = match projection {
                ExpressionNode::Indexed(_) => {
                    let element = match peel(program, reference) {
                        TypeReference::FixedArray(array) => array.element_type,
                        TypeReference::Slice(slice) => slice.element_type,
                        _ => return None,
                    };
                    if !element.is_valid() {
                        return None;
                    }
                    program.child_type_reference(element)
                }
                ExpressionNode::Member(member) => {
                    let TypeReference::Named { symbol, .. } = peel(program, reference) else {
                        return None;
                    };
                    let definition = program.data_definitions.by_symbol(*symbol)?;
                    let mut fields = program
                        .data_members(definition.storage.members)
                        .iter()
                        .filter_map(|node| match node {
                            resolved::data::DataMember::Field(field)
                                if field.name.as_str() == member.member.as_str() =>
                            {
                                Some(field)
                            }
                            _ => None,
                        });
                    let field = fields.next()?;
                    if fields.next().is_some()
                        || (member.selection.field_symbol().is_valid()
                            && member.selection.field_symbol() != field.symbol)
                    {
                        return None;
                    }
                    &field.type_reference
                }
                _ => return None,
            };
        }
        Some(declared_type_method_target(program, reference, target))
    };
    resolve().unwrap_or_else(SymbolHandle::invalid)
}

pub(crate) fn declared_type_method_target(
    program: &resolved::SymbolResolvedTrees,
    reference: &TypeReference,
    target: &resolved::name::DiagnosticName,
) -> SymbolHandle {
    let TypeReference::Named { symbol: owner, .. } = peel(program, reference) else {
        return SymbolHandle::invalid();
    };
    if !owner.is_valid() || program.symbols.get(*owner).kind != SymbolKind::Data {
        return SymbolHandle::invalid();
    }
    let qualified = format!("{}::{}", program.symbols.name(*owner), target.as_str());
    let crate::source_symbols::SymbolLookup::Unique(machine_symbol) = program
        .symbols
        .lookup_signature_free_top_level_from_source_matching(
            &qualified,
            &[SymbolKind::Machine],
            target.source_span(),
            |candidate| {
                if let Some(machine) = program.machines.unique_by_symbol(candidate) {
                    return machine.attached_data_symbol == *owner;
                }
                program.machines.iter().any(|machine| {
                    machine.symbol == candidate && machine.attached_data_symbol == *owner
                })
            },
        )
    else {
        return SymbolHandle::invalid();
    };
    let Some(machine) = program
        .machines
        .unique_by_symbol(machine_symbol)
        .filter(|machine| machine.attached_data_symbol == *owner)
        .or_else(|| {
            program.machines.iter().find(|machine| {
                machine.symbol == machine_symbol && machine.attached_data_symbol == *owner
            })
        })
    else {
        return SymbolHandle::invalid();
    };
    let mut states = program
        .machine_state_handles(machine.states)
        .iter()
        .map(|handle| program.machine_state(*handle))
        .filter(|state| state.name.as_str() == target.as_str());
    let Some(state) = states.next() else {
        return SymbolHandle::invalid();
    };
    if states.next().is_none() {
        state.symbol
    } else {
        SymbolHandle::invalid()
    }
}
