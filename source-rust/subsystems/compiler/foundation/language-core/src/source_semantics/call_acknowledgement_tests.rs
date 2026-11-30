use super::CallOperationalAcknowledgement;

#[test]
fn waiting_axes_are_independent_and_redundant_markers_grant_nothing() {
    let suspend = CallOperationalAcknowledgement {
        acknowledges_suspend: true,
        ..Default::default()
    };
    let block = CallOperationalAcknowledgement {
        acknowledges_block: true,
        ..Default::default()
    };
    assert_eq!(
        suspend.require_envelope(true, true),
        Err("call that may block needs a block acknowledgement")
    );
    assert_eq!(
        block.require_envelope(true, true),
        Err("call that may suspend needs a suspend acknowledgement")
    );
    let both = CallOperationalAcknowledgement {
        acknowledges_suspend: true,
        acknowledges_block: true,
        ..Default::default()
    };
    assert_eq!(both.require_envelope(true, true), Ok(()));
    assert_eq!(both.require_envelope(false, false), Ok(()));
    assert_eq!(
        CallOperationalAcknowledgement::default().require_envelope(false, true),
        Err("call that may block needs a block acknowledgement")
    );
}
