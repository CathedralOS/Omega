// Unit tests verifying service parent graph cycle detection, transitive ancestor closure, and
// distinct live identity table entries during receiving validation.

use super::super::declaration_foundations::validate_services;
use crate::CodecError;
use crate::semantic_module::entry_tests::identity_table;
use semantic_vocabulary::ServiceId;
use terminal_psi::{ServiceDeclaration, TerminalIdentityIndex, TerminalModule};

fn service(id: u32, parents: &[u32]) -> ServiceDeclaration {
    ServiceDeclaration {
        id: ServiceId::new(u64::from(id)).unwrap(),
        identity: TerminalIdentityIndex(id),
        parents: parents
            .iter()
            .map(|&parent| ServiceId::new(u64::from(parent)).unwrap())
            .collect(),
    }
}

fn receive(module: &TerminalModule) -> Result<(), CodecError> {
    let bytes = crate::module_wire::encode_raw(module).unwrap();
    crate::decode_module(&bytes).map(|_| ())
}

#[test]
fn descending_ids_still_require_every_ancestor() {
    let mut module = TerminalModule::declarations();
    module.identities = identity_table(11);
    module.interfaces.services = vec![service(2, &[]), service(7, &[2]), service(11, &[2, 7])];
    receive(&module).unwrap();
    module.interfaces.services[2] = service(11, &[7]);
    assert_eq!(
        receive(&module),
        Err(CodecError::MalformedStructuralFoundation(
            "service parent closure is incomplete"
        ))
    );
}

#[test]
fn shared_forward_parents_finish_once_and_do_not_hide_a_later_cycle() {
    let mut module = TerminalModule::declarations();
    module.identities = identity_table(13);
    module.interfaces.services = vec![
        service(2, &[5, 7, 11]),
        service(5, &[11]),
        service(7, &[11]),
        service(11, &[]),
        service(13, &[]),
    ];
    receive(&module).unwrap();
    module.interfaces.services[2] = service(7, &[11, 13]);
    module.interfaces.services[4] = service(13, &[7]);
    assert_eq!(
        receive(&module),
        Err(CodecError::MalformedStructuralFoundation(
            "service parent graph contains a cycle"
        ))
    );
    // Resolve targets in every row before reporting the earlier cycle.
    for invalid in [13, 17] {
        module.interfaces.services[4] = service(13, &[7, invalid]);
        assert_eq!(
            validate_services(&module),
            Err(CodecError::MalformedStructuralFoundation(
                "service references itself or an unknown parent"
            ))
        );
    }
}

#[test]
fn deep_inheritance_distinguishes_a_back_edge_from_missing_closure() {
    // A single parent per row keeps the fixture linear. The receiver must
    // finish cycle detection before checking the first missing ancestor.
    const DEPTH: u32 = 16_384;
    let mut module = TerminalModule::declarations();
    module.identities = identity_table(DEPTH);
    module.interfaces.services = (1..DEPTH)
        .map(|id| service(id, &[id + 1]))
        .chain([service(DEPTH, &[])])
        .collect();
    assert_eq!(
        receive(&module),
        Err(CodecError::MalformedStructuralFoundation(
            "service parent closure is incomplete"
        ))
    );
    *module.interfaces.services.last_mut().unwrap() = service(DEPTH, &[1]);
    assert_eq!(
        receive(&module),
        Err(CodecError::MalformedStructuralFoundation(
            "service parent graph contains a cycle"
        ))
    );
}

#[test]
fn service_identities_must_name_distinct_live_table_entries() {
    let mut module = TerminalModule::declarations();
    module.identities = identity_table(5);
    module.interfaces.services = (1..=5).map(|id| service(id, &[])).collect();

    // The last live entry is valid both in order and after a permutation.
    for order in [[1, 2, 3, 4, 5], [1, 4, 3, 2, 5]] {
        for (service, id) in module.interfaces.services.iter_mut().zip(order) {
            service.identity = TerminalIdentityIndex(id);
        }
        receive(&module).unwrap();
        for bad in [6, u32::MAX, 0, 1, 4] {
            module.interfaces.services[4].identity = TerminalIdentityIndex(bad);
            assert_eq!(
                receive(&module),
                Err(CodecError::MalformedStructuralFoundation(
                    "service identity"
                )),
                "invalid identity {bad} in {order:?}"
            );
        }
    }
}
