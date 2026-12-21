use super::*;
use crate::test_support::{
    function_with_body, parameter_at, reference_type, scalar_field, sum_type, ty, u64_type,
};
use semantic_vocabulary::MachineId;
use terminal_psi::{StructuralFieldType, StructuralTypeDeclaration, TerminalIdentityTableBuilder};
use verified_optimization_input::reference_slots::writable_candidates;

fn candidate(machine: u64, structural_type: u64, access: StructuralAccess) -> AbstractFunction {
    let mut parameter = parameter_at(machine, ty(structural_type));
    parameter.access = access;
    let mut function = function_with_body(vec![parameter], Vec::new());
    function.machine = MachineId::new(machine).unwrap();
    function
}

fn direct_candidates<'plan>(
    functions: &'plan [AbstractFunction],
    types: &[StructuralTypeDeclaration],
) -> Vec<&'plan AbstractFunction> {
    functions
        .iter()
        .filter(|function| {
            function.structural_parameters.iter().any(|parameter| {
                DescriptorSlotKind::References
                    .writable_slots(
                        types,
                        parameter.place,
                        parameter.structural_type,
                        parameter.access,
                    )
                    .is_none_or(|slots| !slots.is_empty())
            })
        })
        .collect()
}

#[test]
fn writable_candidates_preserve_access_and_unknown_contents() {
    use StructuralAccess::{MutableBorrow, Owned, SharedBorrow, WriteOnlyBorrow};
    let mut names = TerminalIdentityTableBuilder::default();
    let plain = sum_type(1, names.intern("Plain"), &mut names, &[]);
    let reference = reference_type(2, names.intern("Reference"), ty(1));
    let mut field = scalar_field(1, names.intern("link"), u64_type());
    field.field_type = StructuralFieldType::Structural(ty(2));
    let nested = sum_type(3, names.intern("Nested"), &mut names, &[field]);
    let mut opaque = sum_type(4, names.intern("Parameter"), &mut names, &[]);
    opaque.shape = StructuralTypeShape::TypeParameter;
    let types = [plain, reference, nested, opaque];
    let mut functions = Vec::new();
    for structural_type in [1, 2, 3, 4, 5, 3, 2, 1] {
        for access in [Owned, MutableBorrow, WriteOnlyBorrow, SharedBorrow] {
            functions.push(candidate(
                functions.len() as u64 + 1,
                structural_type,
                access,
            ));
        }
    }
    let expected = direct_candidates(&functions, &types);
    assert!(!expected.is_empty());
    assert!(expected.len() < functions.len());
    assert_eq!(writable_candidates(functions.iter(), &types), expected);
}

#[test]
fn repeated_parameter_inventory() {
    use std::hint::black_box;
    use std::time::Instant;
    let mut names = TerminalIdentityTableBuilder::default();
    let mut types = Vec::new();
    for identity in 1..=512 {
        let mut field = scalar_field(1, names.intern("child"), u64_type());
        if identity > 1 && identity % 8 != 1 {
            field.field_type = StructuralFieldType::Structural(ty(identity - 1));
        }
        types.push(sum_type(
            identity,
            names.intern(&format!("Item{identity}")),
            &mut names,
            &[field],
        ));
    }
    let functions: Vec<_> = (1..=17_603)
        .map(|machine| {
            candidate(
                machine,
                (machine % 64 + 1) * 8,
                StructuralAccess::MutableBorrow,
            )
        })
        .collect();
    for _ in 0..5 {
        let start = Instant::now();
        let expected = direct_candidates(black_box(&functions), black_box(&types));
        let direct = start.elapsed();
        let start = Instant::now();
        let indexed = writable_candidates(black_box(&functions).iter(), black_box(&types));
        let elapsed = start.elapsed();
        assert_eq!(black_box(indexed), expected);
        assert!(expected.is_empty());
        println!("direct {direct:?} indexed {elapsed:?}");
    }
}
