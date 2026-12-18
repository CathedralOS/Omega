// Encodes and decodes installed-interrupt registration records linking a machine-local
// operation to its registrar boundary, slot commitment, and callbacks.

use super::super::super::super::wire_fields::{
    Bytes, Digest, Id, List, Nominal, Strings, Text, wire_record,
};
use terminal_psi::TerminalInstalledInterruptRegistration;

// @Volatile: Field order is fixed by the Psi wire layout (`machine` leads as a non-zero u64 ID).
wire_record! {
    Registration: TerminalInstalledInterruptRegistration {
        machine: Id,
        operation: Id,
        installer: Id,
        service: Id,
        registrar_boundary: Id,
        registrar: Nominal,
        registrar_owner: Nominal,
        registrar_application: Text,
        registrar_declaring_application: Text,
        registrar_arguments: Strings,
        registrar_lifetimes: Strings,
        registrar_requirement: Text,
        slot_declaration: Nominal,
        slot_commitment: Digest,
        slot_encoding: Bytes,
        callbacks: List<super::super::callback_application_wire::Application>,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sections::semantic_module::wire::{Reader, Writer};
    use crate::sections::semantic_module::wire_fields::Field;
    use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, ServiceId};

    #[test]
    fn installed_interrupt_wire_retains_machine_local_operation_and_rejects_truncation() {
        let nominal =
            terminal_psi::NominalDeclarationIdentity::new(terminal_psi::TerminalIdentityIndex(1));
        let registration = TerminalInstalledInterruptRegistration {
            machine: MachineId::new(3).unwrap(),
            operation: OperationId::new(7).unwrap(),
            installer: BoundaryMachineId::new(1).unwrap(),
            service: ServiceId::new(1).unwrap(),
            registrar_boundary: BoundaryMachineId::new(2).unwrap(),
            registrar: nominal.clone(),
            registrar_owner: nominal.clone(),
            registrar_application: "Registrar".into(),
            registrar_declaring_application: "Registrar".into(),
            registrar_arguments: Vec::new(),
            registrar_lifetimes: Vec::new(),
            registrar_requirement: "Registrar::install".into(),
            slot_declaration: nominal,
            slot_commitment: [3; 32],
            slot_encoding: vec![1, 2],
            callbacks: Vec::new(),
        };
        let mut writer = Writer::default();
        Registration::write(&mut writer, &registration).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        assert_eq!(Registration::read(&mut reader).unwrap(), registration);
        assert_eq!(reader.remaining(), 0);
        for length in 0..bytes.len() {
            assert!(Registration::read(&mut Reader::new(&bytes[..length])).is_err());
        }
        let mut another_owner = registration.clone();
        another_owner.machine = MachineId::new(4).unwrap();
        let mut writer = Writer::default();
        Registration::write(&mut writer, &another_owner).unwrap();
        let changed = writer.finish();
        assert_ne!(bytes, changed);
        assert_eq!(
            Registration::read(&mut Reader::new(&changed)).unwrap(),
            another_owner
        );
        let mut absent_owner = bytes;
        absent_owner[..8].fill(0);
        assert!(Registration::read(&mut Reader::new(&absent_owner)).is_err());
    }
}
