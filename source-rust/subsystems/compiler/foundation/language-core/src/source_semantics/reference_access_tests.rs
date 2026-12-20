use super::ReferenceAccess::{Mutable, Shared, WriteOnly};

#[test]
fn reborrowing_preserves_the_parent_access_limit() {
    assert!(Shared.forms(Shared));
    assert!(!Shared.forms(Mutable));
    assert!(!Shared.forms(WriteOnly));

    assert!(Mutable.forms(Shared));
    assert!(Mutable.forms(Mutable));
    assert!(Mutable.forms(WriteOnly));

    assert!(!WriteOnly.forms(Shared));
    assert!(!WriteOnly.forms(Mutable));
    assert!(WriteOnly.forms(WriteOnly));
}
