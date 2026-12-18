// Unit tests verifying `NativeCodeCatalogs` Arc sharing and canonical callable wire encoding.

use super::*;
use semantic_vocabulary::{ContractId, ServiceId};
use terminal_psi::{
    TerminalCallableEnvelope, TerminalCallableTermination, TerminalDeclarationEnvelope,
};

#[test]
fn catalogs_share_records_and_the_existing_complete_encoding() {
    let callables = TerminalCallableCatalog {
        declaration_envelopes: vec![TerminalDeclarationEnvelope {
            contract: ContractId::new(9).unwrap(),
            envelope: TerminalCallableEnvelope {
                service_reach: vec![ServiceId::new(4).unwrap()],
                invocations: Vec::new(),
                suspends: true,
                blocks: false,
                termination: TerminalCallableTermination::NotGuaranteed,
            },
        }],
        ..Default::default()
    };
    let catalogs = NativeCodeCatalogs::seal(callables.clone()).unwrap();
    let copy = catalogs.clone();
    assert!(Arc::ptr_eq(&catalogs.0, &copy.0));
    assert_eq!(catalogs.callables(), &callables);
    assert_eq!(
        catalogs.0.callable_bytes,
        psi_callable_encoding::encode_callable_catalog(&callables).unwrap()
    );
    let mut bytes = Vec::new();
    catalogs.encode(|part| bytes.extend_from_slice(part));
    assert!(bytes.ends_with(&catalogs.0.callable_bytes));
}
