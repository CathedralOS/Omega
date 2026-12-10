// We classify bounded byte owner storage at invocation (borrowed as an owner
// loan or passed by value) and shared loans of records whose members are plain
// storage or shared-view descriptors. Keeping borrowed owner loans distinct
// from by-value `{length, bytes}` parameters prevents readable owner storage
// from authorizing an address join or turning an owned argument into a borrowed
// pointer.

use semantic_vocabulary::StructuralTypeId;
use structural_storage::structural_type_catalog::unique_structural_type;
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralTypeDeclaration, StructuralTypeShape, reading_borrow_pair_pattern,
};

// Native geometry uses the same field-type rules as source checking.
pub use terminal_semantics::borrowed_storage_field_type as loaned_field_type;

pub fn is_bounded_owner_loan<'a>(
    parameter: &StructuralParameterDeclaration,
    lookup: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration>,
) -> bool {
    matches!(parameter.access, reading_borrow_pair_pattern!())
        && parameter.multiplicity == StructuralMultiplicity::Unrestricted
        && parameter.projected_qualifications.is_empty()
        && lookup(parameter.structural_type)
            .is_some_and(|declaration| declaration.shape.is_bounded_owned_byte_sequence())
}

pub fn is_bounded_owner_loan_in(
    parameter: &StructuralParameterDeclaration,
    types: &[StructuralTypeDeclaration],
) -> bool {
    is_bounded_owner_loan(parameter, |identity| {
        unique_structural_type(types.iter(), identity)
    })
}

pub fn is_shared_byte_view<'a>(
    parameter: &StructuralParameterDeclaration,
    lookup: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration>,
) -> bool {
    parameter.access == StructuralAccess::SharedBorrow
        && parameter.multiplicity == StructuralMultiplicity::Unrestricted
        && parameter.projected_qualifications.is_empty()
        && lookup(parameter.structural_type).is_some_and(|declaration| {
            matches!(
                declaration.shape,
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
            )
        })
}

pub fn is_owned_bounded_byte_parameter<'a>(
    parameter: &StructuralParameterDeclaration,
    lookup: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration>,
) -> bool {
    parameter.access == StructuralAccess::Owned
        && parameter.multiplicity == StructuralMultiplicity::Unrestricted
        && parameter.projected_qualifications.is_empty()
        && lookup(parameter.structural_type)
            .is_some_and(|declaration| declaration.shape.is_bounded_owned_byte_sequence())
}

pub fn is_owned_bounded_byte_parameter_in(
    parameter: &StructuralParameterDeclaration,
    types: &[StructuralTypeDeclaration],
) -> bool {
    is_owned_bounded_byte_parameter(parameter, |identity| {
        unique_structural_type(types.iter(), identity)
    })
}

pub fn is_shared_view_carrier_loan<'a>(
    parameter: &StructuralParameterDeclaration,
    lookup: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> + Copy,
) -> bool {
    parameter.access == StructuralAccess::SharedBorrow
        && parameter.multiplicity == StructuralMultiplicity::Unrestricted
        && parameter.projected_qualifications.is_empty()
        && lookup(parameter.structural_type).is_some_and(|declaration| {
            let mut active = ActiveTypeStack::new();
            view_carrier_shape(declaration, lookup, &mut active)
        })
}

pub fn is_shared_view_carrier_loan_in(
    parameter: &StructuralParameterDeclaration,
    types: &[StructuralTypeDeclaration],
) -> bool {
    is_shared_view_carrier_loan(parameter, |identity| {
        unique_structural_type(types.iter(), identity)
    })
}

const ACTIVE_STACK_INLINE: usize = 8;

struct ActiveTypeStack {
    inline: [Option<StructuralTypeId>; ACTIVE_STACK_INLINE],
    inline_len: usize,
    overflow: Vec<StructuralTypeId>,
}

impl ActiveTypeStack {
    fn new() -> Self {
        Self {
            inline: [None; ACTIVE_STACK_INLINE],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    fn contains(&self, id: StructuralTypeId) -> bool {
        self.inline[..self.inline_len].contains(&Some(id)) || self.overflow.contains(&id)
    }

    fn push(&mut self, id: StructuralTypeId) {
        if self.inline_len < ACTIVE_STACK_INLINE {
            self.inline[self.inline_len] = Some(id);
            self.inline_len += 1;
        } else {
            self.overflow.push(id);
        }
    }

    fn pop(&mut self) {
        if !self.overflow.is_empty() {
            self.overflow.pop();
        } else if self.inline_len > 0 {
            self.inline_len -= 1;
            self.inline[self.inline_len] = None;
        }
    }
}

fn view_carrier_shape<'a>(
    declaration: &StructuralTypeDeclaration,
    lookup: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> + Copy,
    active: &mut ActiveTypeStack,
) -> bool {
    fn member_valid<'a>(
        field_type: &terminal_psi::StructuralFieldType,
        lookup: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> + Copy,
        active: &mut ActiveTypeStack,
    ) -> bool {
        match field_type {
            terminal_psi::StructuralFieldType::Structural(child) => {
                let Some(child_declaration) = lookup(*child) else {
                    return false;
                };
                if active.contains(child_declaration.id) {
                    return false;
                }
                match &child_declaration.shape {
                    StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                        ..
                    }) => true,
                    _ => {
                        active.push(child_declaration.id);
                        let valid = view_carrier_shape(child_declaration, lookup, active);
                        active.pop();
                        valid
                    }
                }
            }
            terminal_psi::StructuralFieldType::ByteSequence(
                ByteSequenceCarrier::BoundedOwned { .. },
            )
            | terminal_psi::StructuralFieldType::PredicateByteSequence {
                carrier: ByteSequenceCarrier::BoundedOwned { .. },
                ..
            } => true,
            terminal_psi::StructuralFieldType::ByteSequence(
                ByteSequenceCarrier::BorrowedView { .. },
            )
            | terminal_psi::StructuralFieldType::PredicateByteSequence {
                carrier: ByteSequenceCarrier::BorrowedView { .. },
                ..
            } => true,
            terminal_psi::StructuralFieldType::Erased { .. } => true,
            _ => field_type.scalar_type().is_some(),
        }
    }
    match &declaration.shape {
        terminal_psi::record_or_mixed_shape_pattern!(fields) => fields.iter().all(|field| {
            field.relevance.is_erased()
                && matches!(
                    field.field_type,
                    terminal_psi::StructuralFieldType::Erased { .. }
                )
                || (field.relevance == terminal_psi::BindingRelevance::Relevant
                    && member_valid(&field.field_type, lookup, active))
        }),
        _ => false,
    }
}
