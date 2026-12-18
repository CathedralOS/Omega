// Unit tests verifying that `CallOperationalAcknowledgement` checks `suspends`
// and `blocks` independently under the 3-state modality lattice.

use super::{CallOperationalAcknowledgement, OperationalModality};

#[test]
fn waiting_axes_are_independent_and_redundant_markers_grant_nothing() {
    let suspend_may = CallOperationalAcknowledgement {
        suspend_modality: OperationalModality::May,
        ..Default::default()
    };
    let block_may = CallOperationalAcknowledgement {
        block_modality: OperationalModality::May,
        ..Default::default()
    };
    let both_may = CallOperationalAcknowledgement {
        suspend_modality: OperationalModality::May,
        block_modality: OperationalModality::May,
        ..Default::default()
    };
    let suspend_must = CallOperationalAcknowledgement {
        suspend_modality: OperationalModality::Must,
        ..Default::default()
    };
    let none = CallOperationalAcknowledgement::default();

    assert!(!none.has_waiting_acknowledgement());
    assert!(suspend_may.has_waiting_acknowledgement());
    assert!(block_may.has_waiting_acknowledgement());
    assert!(both_may.has_waiting_acknowledgement());

    assert_eq!(
        suspend_may.require_modalities(OperationalModality::May, OperationalModality::May),
        Err("call that may block needs a `blocks?` or `blocks` acknowledgement")
    );
    assert_eq!(
        block_may.require_modalities(OperationalModality::May, OperationalModality::May),
        Err("call that may suspend needs a `suspends?` or `suspends` acknowledgement")
    );
    assert_eq!(
        none.require_modalities(OperationalModality::May, OperationalModality::May),
        Err("call that may suspend and block needs matching `suspends`/`blocks` acknowledgements")
    );
    assert_eq!(
        both_may.require_modalities(OperationalModality::May, OperationalModality::May),
        Ok(())
    );
    assert_eq!(
        both_may.require_modalities(OperationalModality::Never, OperationalModality::Never),
        Ok(())
    );
    assert_eq!(
        none.require_modalities(OperationalModality::Never, OperationalModality::May),
        Err("call that may block needs a `blocks?` or `blocks` acknowledgement")
    );
    assert_eq!(
        suspend_must.require_modalities(OperationalModality::May, OperationalModality::Never),
        Err(
            "bare `suspends` acknowledgement requires a guaranteed-suspending callee; write `suspends?` for a possibly-suspending call"
        )
    );
    assert_eq!(
        suspend_must.require_modalities(OperationalModality::Must, OperationalModality::Never),
        Ok(())
    );
}
