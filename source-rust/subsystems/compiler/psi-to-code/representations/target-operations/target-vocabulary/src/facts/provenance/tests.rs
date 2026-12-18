// Unit tests verifying disjoint `CallSiteOwner` identities across operations, edges, and
// installation helper roles.

use super::{CallSiteOwner, InstallationCallRole};
use semantic_vocabulary::{EdgeId, OperationId};

#[test]
fn call_site_owner_preserves_disjoint_operation_and_cleanup_action_identities() {
    let operation = OperationId::new(7).expect("nonzero operation");
    let edge = EdgeId::new(7).expect("nonzero edge");

    let operation_owner = CallSiteOwner::Operation(operation);
    assert_eq!(operation_owner.operation(), Some(operation));
    assert_eq!(operation_owner.edge(), None);

    let edge_owner = CallSiteOwner::CleanupAction {
        edge,
        action_ordinal: 3,
    };
    assert_eq!(edge_owner.operation(), None);
    assert_eq!(edge_owner.edge(), Some(edge));
    assert_eq!(edge_owner.cleanup_action_ordinal(), Some(3));
    assert_eq!(operation_owner.cleanup_action_ordinal(), None);
    assert_ne!(operation_owner, edge_owner);
    assert_eq!(
        CallSiteOwner::from(semantic_vocabulary::InvocationSite::Cleanup {
            edge,
            action_ordinal: 3,
        }),
        edge_owner,
    );
    assert_ne!(
        CallSiteOwner::from(semantic_vocabulary::InvocationSite::Cleanup {
            edge,
            action_ordinal: 4,
        }),
        edge_owner,
    );
}

#[test]
fn installation_helpers_keep_source_operation_and_distinct_roles() {
    let operation = OperationId::new(7).expect("operation");
    let validate = CallSiteOwner::Installation {
        operation,
        role: InstallationCallRole::Validate,
    };
    let work = CallSiteOwner::Installation {
        operation,
        role: InstallationCallRole::Work,
    };
    for helper in [validate, work] {
        assert_eq!(helper.operation(), Some(operation));
        assert_eq!(helper.edge(), None);
        assert_eq!(helper.cleanup_action_ordinal(), None);
        assert_ne!(helper, CallSiteOwner::Operation(operation));
    }
    assert_ne!(validate, work);
}
