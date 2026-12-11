use crate::source_symbols::SymbolTable;
use arena::RetainedArena as Arena;
use symbols::{SymbolHandle, SymbolKind};

use crate::names::lookup::child_symbol_by_kinds;
use crate::names::scopes::MachineScope;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::TypeReference;

fn type_reference_symbol(
    child_type_references: &Arena<TypeReference>,
    type_reference: &TypeReference,
) -> SymbolHandle {
    match type_reference {
        crate::source_resolved::types::TypeReference::AliasUse { expansion, .. } => {
            type_reference_symbol(child_type_references, expansion)
        }
        crate::source_resolved::types::TypeReference::Reference(reference) => {
            type_reference_symbol(
                child_type_references,
                child_type_references.get(reference.referee),
            )
        }
        TypeReference::Constrained(constrained) => type_reference_symbol(
            child_type_references,
            child_type_references.get(constrained.base_type),
        ),
        TypeReference::FixedArray(fixed_array) => type_reference_symbol(
            child_type_references,
            child_type_references.get(fixed_array.element_type),
        ),
        TypeReference::Slice(slice) => type_reference_symbol(
            child_type_references,
            child_type_references.get(slice.element_type),
        ),
        TypeReference::Generic(generic) => generic.base_symbol,
        TypeReference::ConstExpression(_) | TypeReference::Callable { .. } => {
            SymbolHandle::invalid()
        }
        TypeReference::Named { symbol, .. } => *symbol,
        TypeReference::Unit => SymbolHandle::invalid(),
    }
}

pub(in crate::names) fn call_target_for_type_reference(
    machine: &MachineScope<'_>,
    symbols: &SymbolTable,
    child_type_references: &Arena<TypeReference>,
    type_reference: &TypeReference,
    target: &DiagnosticName,
) -> SymbolHandle {
    let type_symbol = type_reference_symbol(child_type_references, type_reference);
    if !type_symbol.is_valid() {
        return SymbolHandle::invalid();
    }
    if symbols.get(type_symbol).kind == SymbolKind::Trait {
        return machine
            .lexical_requirements
            .select_in(symbols, type_symbol, target.as_str());
    }
    let direct_child =
        child_symbol_by_kinds(symbols, type_symbol, &[SymbolKind::State], target.as_str());
    if direct_child.is_valid() {
        return direct_child;
    }

    if matches!(symbols.get(type_symbol).kind, SymbolKind::Data) {
        return machine.attached_call_target(symbols, type_symbol, target);
    }

    SymbolHandle::invalid()
}
