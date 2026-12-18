// Unit tests for `operator_applications`: verifies checked-call relocation validation against exact and tampered addends and origins.

use super::{
    Architecture, RelocationKind, RelocationOrigin, RelocationRecord, SectionKind,
    validate_checked_call_relocation,
};

fn checked_call_relocation() -> RelocationRecord {
    RelocationRecord {
        origin: RelocationOrigin::SemanticOperation {
            function_symbol_handle: native_object::ObjectSymbolHandle::from_arena_index(1),
            operation_identity: 3,
        },
        section: SectionKind::Text,
        offset: 12,
        byte_width: 4,
        symbol_handle: native_object::ObjectSymbolHandle::from_arena_index(2),
        addend: 0,
        kind: RelocationKind::X86_64Relative32,
    }
}

fn validate(relocation: &RelocationRecord) -> Result<(), &'static str> {
    validate_checked_call_relocation(
        semantic_vocabulary::MachineId::new(2).expect("callee"),
        semantic_vocabulary::MachineId::new(2).expect("callee"),
        6,
        Architecture::X86_64,
        native_object::ObjectSymbolHandle::from_arena_index(1),
        native_object::ObjectSymbolHandle::from_arena_index(2),
        semantic_vocabulary::OperationId::new(3).expect("operation"),
        10,
        16,
        relocation,
    )
}

#[test]
fn checked_call_relocation_binds_exact_semantic_call() {
    validate(&checked_call_relocation()).expect("exact relocation");
}

#[test]
fn checked_call_relocation_rejects_substituted_addend_and_owner() {
    let mut relocation = checked_call_relocation();
    relocation.addend = 1;
    assert!(validate(&relocation).is_err());

    relocation = checked_call_relocation();
    relocation.origin = RelocationOrigin::SemanticOperation {
        function_symbol_handle: native_object::ObjectSymbolHandle::from_arena_index(1),
        operation_identity: 4,
    };
    assert!(validate(&relocation).is_err());
}
