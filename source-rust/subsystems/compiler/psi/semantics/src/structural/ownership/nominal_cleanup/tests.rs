// Unit tests for `nominal_cleanup`: verifies that only machines explicitly
// listed in `authorized_consumers` by the carrier's `AccessPlan` may decompose
// it, with no ambient owning-package privilege.

use super::nominal_cleanup::decomposition_authorized;
use semantic_vocabulary::MachineId;
use terminal_psi::{
    NominalCleanupSelection, NominalDeclarationIdentity, TerminalIdentityTableBuilder,
};

const OWNER: &str = "4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d";

fn machine(id: u64) -> MachineId {
    MachineId::new(id).unwrap()
}

fn lease_selection(
    cleanup_machine: Option<MachineId>,
    authorized_consumers: Vec<MachineId>,
) -> NominalCleanupSelection {
    let mut identities = TerminalIdentityTableBuilder::default();
    let carrier = identities.intern(&format!(
        "named(name(nominal\\(package-owner\\(32:{OWNER}\\)\\,path\\(Lease\\)\\)))"
    ));
    NominalCleanupSelection {
        declaration: NominalDeclarationIdentity::new(carrier),
        cleanup_machine,
        authorized_consumers,
    }
}

#[test]
fn explicitly_authorized_consumer_may_take_carrier_apart() {
    let selection = lease_selection(Some(machine(1)), vec![machine(1), machine(2)]);
    assert_eq!(decomposition_authorized(&selection, machine(1)), Ok(()));
    assert_eq!(decomposition_authorized(&selection, machine(2)), Ok(()));
}

#[test]
fn consumer_only_policy_without_auto_cleanup_authorizes_listed_consumers() {
    let selection = lease_selection(None, vec![machine(2), machine(3)]);
    assert_eq!(decomposition_authorized(&selection, machine(2)), Ok(()));
    assert_eq!(decomposition_authorized(&selection, machine(3)), Ok(()));
    assert_eq!(
        decomposition_authorized(&selection, machine(4)),
        Err("only an authorized consumer in the carrier's access plan may decompose it")
    );
}

#[test]
fn unlisted_machine_even_in_same_package_may_not_take_carrier_apart() {
    let selection = lease_selection(Some(machine(1)), vec![machine(1)]);
    assert_eq!(
        decomposition_authorized(&selection, machine(2)),
        Err("only an authorized consumer in the carrier's access plan may decompose it")
    );
}
