// Classifies and validates structural operand ownership roles for compiler-owned placement lifecycle operations (`View`).

use terminal_psi::{
    StructuralAccess, StructuralArgument, TerminalAccessLifecycleOperation as LifecycleOperation,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AccessLifecycleOperands {
    View {
        storage: StructuralArgument, // Shared or exclusive reading borrow retained across the view.
        profile: StructuralArgument, // Shared borrow of the placement profile.
    },
}

impl AccessLifecycleOperands {
    pub fn from_arguments(
        operation: LifecycleOperation,
        arguments: &[StructuralArgument],
    ) -> Result<Self, &'static str> {
        match (operation, arguments) {
            (LifecycleOperation::View, [storage, profile])
                if matches!(storage.access, terminal_psi::reading_borrow_pair_pattern!())
                    && profile.access == StructuralAccess::SharedBorrow =>
            {
                Ok(Self::View {
                    storage: storage.clone(),
                    profile: profile.clone(),
                })
            }
            _ => Err("access lifecycle operands differ from the operation's ownership roles"),
        }
    }

    pub fn arguments(&self) -> impl Iterator<Item = &StructuralArgument> {
        match self {
            Self::View { storage, profile } => [storage, profile],
        }
        .into_iter()
    }

    pub const fn operation(&self) -> LifecycleOperation {
        match self {
            Self::View { .. } => LifecycleOperation::View,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AccessLifecycleOperands, LifecycleOperation, StructuralAccess, StructuralArgument,
    };
    use semantic_vocabulary::PlaceId;
    use terminal_psi::{StructuralPathSegment, TerminalIdentityIndex};

    fn argument(place: u64, access: StructuralAccess) -> StructuralArgument {
        StructuralArgument {
            place: PlaceId::new(place).expect("place"),
            access,
            path: Vec::new().into(),
        }
    }

    #[test]
    fn view_operands_retain_each_original_projection_in_role_order() {
        let mut storage = argument(1, StructuralAccess::SharedBorrow);
        storage
            .path
            .push(StructuralPathSegment::Field(TerminalIdentityIndex(7)));
        let mut profile = argument(2, StructuralAccess::SharedBorrow);
        profile.path.push(StructuralPathSegment::Referent);
        let expected = vec![storage.clone(), profile.clone()];
        let operands = AccessLifecycleOperands::from_arguments(LifecycleOperation::View, &expected)
            .expect("borrowed storage and shared profile");
        assert_eq!(operands.arguments().cloned().collect::<Vec<_>>(), expected);
        assert_eq!(operands.operation(), LifecycleOperation::View);

        let mutable_storage = argument(1, StructuralAccess::MutableBorrow);
        let mutable_expected = vec![mutable_storage, profile];
        let mutable_operands =
            AccessLifecycleOperands::from_arguments(LifecycleOperation::View, &mutable_expected)
                .expect("mutable storage and shared profile");
        assert_eq!(
            mutable_operands.arguments().cloned().collect::<Vec<_>>(),
            mutable_expected
        );
        assert_eq!(mutable_operands.operation(), LifecycleOperation::View);
    }

    #[test]
    fn view_operands_reject_changed_access_missing_or_extra_roles() {
        let original = vec![
            argument(1, StructuralAccess::SharedBorrow),
            argument(2, StructuralAccess::SharedBorrow),
        ];
        let mut owned_storage = original.clone();
        owned_storage[0].access = StructuralAccess::Owned;
        assert!(
            AccessLifecycleOperands::from_arguments(LifecycleOperation::View, &owned_storage)
                .is_err()
        );

        let mut mutable_profile = original.clone();
        mutable_profile[1].access = StructuralAccess::MutableBorrow;
        assert!(
            AccessLifecycleOperands::from_arguments(LifecycleOperation::View, &mutable_profile)
                .is_err()
        );

        assert!(
            AccessLifecycleOperands::from_arguments(LifecycleOperation::View, &original[..1])
                .is_err()
        );
        let mut extra = original.clone();
        extra.push(argument(3, StructuralAccess::SharedBorrow));
        assert!(AccessLifecycleOperands::from_arguments(LifecycleOperation::View, &extra).is_err());
    }
}
