use super::super::terminal_authority_permission_policy::{
    TerminalAuthorityPermissionPolicyRow, terminal_authority_permission_policy_with_rows,
};
use super::*;
use build_providers::plans::{ProviderPlanDigest, ServiceSchemaDigest};
use build_providers::selections::SelectedProviderPlanFacts;
use language_core::BuiltinFunction;
use terminal_authority_receipts::{
    TerminalAuthorityClosureLeaf, TerminalAuthorityClosureLeafOrigin,
    TerminalAuthorityClosureReviewReceipt,
};

#[test]
fn mask_intrinsics_have_only_interrupt_control() {
    use BuiltinFunction::*;
    use TerminalAuthorityClass::*;
    let policy = current_terminal_authority_policy();
    for (function, expected) in [
        (AsmDisableInterrupts, vec![InterruptControl]),
        (AsmEnableInterrupts, vec![InterruptControl]),
        (AsmInterruptReturn, vec![MachineControl, InterruptControl]),
        (AsmIretqRegisters, vec![MachineControl, InterruptControl]),
        (AsmSystemReturn, vec![MachineControl, InterruptControl]),
        (AsmHlt, vec![MachineControl]),
        (AsmSwapgs, vec![MachineControl]),
        (AsmRestoreFlags, vec![MachineControl]),
        (AsmReadCr2, vec![MachineControl]),
        (AsmReadCr3, vec![MachineControl]),
        (AsmWriteCr3, vec![MachineControl]),
        (AsmPortIn, vec![PortIo]),
        (AsmPortOut, vec![PortIo]),
        (AsmFullFence, vec![]),
        (AsmSnapshotFlags, vec![]),
        (AsmFxSave64, vec![]),
        (AsmFxRstor64, vec![]),
    ] {
        let mechanism = CompilerIntrinsicExecutionIdentity::BuiltinFunction(function);
        assert_eq!(
            policy.classify(mechanism).unwrap().classes(),
            expected.as_slice(),
            "{function:?} under {:?}",
            policy.identity(),
        );
    }
}

#[test]
fn mask_receiving_permissions_use_exact_classes_and_rows() {
    use BuiltinFunction::*;
    use TerminalAuthorityClass::*;
    let physical = current_terminal_authority_policy();
    let mut names = terminal_psi::TerminalIdentityTable::default().into_builder();
    let requirement = names.intern("Mask::update");
    let names = names.build();
    let schema = ServiceSchemaDigest::from_digest([1; 32]);
    let plan = ProviderPlanDigest::from_digest([2; 32]);
    for (function, allowed, missing) in [
        (AsmDisableInterrupts, vec![InterruptControl], None),
        (AsmEnableInterrupts, vec![InterruptControl], None),
        (
            AsmDisableInterrupts,
            vec![MachineControl],
            Some(InterruptControl),
        ),
        (AsmDisableInterrupts, vec![], Some(InterruptControl)),
        (
            AsmDisableInterrupts,
            vec![MachineControl, InterruptControl],
            None,
        ),
        (AsmReadCr2, vec![InterruptControl], Some(MachineControl)),
        (AsmReadCr2, vec![MachineControl], None),
        (AsmSwapgs, vec![InterruptControl], Some(MachineControl)),
        (AsmSwapgs, vec![MachineControl], None),
        (AsmWriteCr3, vec![InterruptControl], Some(MachineControl)),
        (
            AsmInterruptReturn,
            vec![MachineControl],
            Some(InterruptControl),
        ),
        (
            AsmInterruptReturn,
            vec![InterruptControl],
            Some(MachineControl),
        ),
        (
            AsmInterruptReturn,
            vec![MachineControl, InterruptControl],
            None,
        ),
        (
            AsmIretqRegisters,
            vec![MachineControl],
            Some(InterruptControl),
        ),
        (
            AsmIretqRegisters,
            vec![InterruptControl],
            Some(MachineControl),
        ),
        (
            AsmIretqRegisters,
            vec![MachineControl, InterruptControl],
            None,
        ),
        (
            AsmSystemReturn,
            vec![MachineControl],
            Some(InterruptControl),
        ),
        (
            AsmSystemReturn,
            vec![InterruptControl],
            Some(MachineControl),
        ),
        (
            AsmSystemReturn,
            vec![MachineControl, InterruptControl],
            None,
        ),
        (AsmFxSave64, vec![], None),
        (AsmFxRstor64, vec![], None),
    ] {
        let permissions = terminal_authority_permission_policy_with_rows(
            vec![TerminalAuthorityPermissionPolicyRow::new(
                schema,
                requirement,
                TerminalAuthorityDisposition::from_classes(allowed),
            )],
            names.clone(),
        )
        .unwrap();
        assert!(
            permissions
                .permission_for(schema, "OtherMask::update")
                .is_err()
        );
        assert!(
            permissions
                .permission_for(ServiceSchemaDigest::from_digest([9; 32]), "Mask::update",)
                .is_err()
        );
        let mechanism = CompilerIntrinsicExecutionIdentity::BuiltinFunction(function);
        let leaf = TerminalAuthorityClosureLeaf::new(
            schema,
            requirement,
            requirement,
            plan,
            mechanism.into(),
            TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
            Some(physical.classify(mechanism).unwrap()),
            Some(permissions.permission_for(schema, "Mask::update").unwrap()),
        );
        if let Some(class) = missing {
            assert_eq!(
                format!("{:?}", leaf.unwrap_err()),
                format!("ExercisedAuthorityNotPermitted {{ class: {class:?} }}")
            );
        } else {
            TerminalAuthorityClosureReviewReceipt::from_reviewed_leaves(
                [3; 32],
                target::TargetProfile::LinuxX64.native_target(),
                SelectedProviderPlanFacts::default().identity_digest(),
                physical.identity(),
                Some(permissions.identity()),
                vec![leaf.unwrap()],
                &names,
            )
            .unwrap();
        }
    }
    let absent = terminal_authority_permission_policy_with_rows(vec![], names.clone()).unwrap();
    assert!(absent.permission_for(schema, "Mask::update").is_err());
    // Classification without a requested receiver policy grants no receiving admission.
    let mechanism = CompilerIntrinsicExecutionIdentity::BuiltinFunction(AsmDisableInterrupts);
    let classified = TerminalAuthorityClosureLeaf::new(
        schema,
        requirement,
        requirement,
        plan,
        mechanism.into(),
        TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
        Some(physical.classify(mechanism).unwrap()),
        None,
    )
    .unwrap();
    TerminalAuthorityClosureReviewReceipt::from_reviewed_leaves(
        [3; 32],
        target::TargetProfile::LinuxX64.native_target(),
        SelectedProviderPlanFacts::default().identity_digest(),
        physical.identity(),
        None,
        vec![classified],
        &names,
    )
    .unwrap();
}

#[test]
fn mask_compiler_rows_cannot_be_overridden() {
    for function in [
        BuiltinFunction::AsmDisableInterrupts,
        BuiltinFunction::AsmEnableInterrupts,
    ] {
        let intrinsic = CompilerIntrinsicExecutionIdentity::BuiltinFunction(function);
        let result = terminal_authority_policy_with_rows(vec![TerminalAuthorityPolicyRow::new(
            intrinsic.into(),
            TerminalAuthorityDisposition::from_classes([]),
        )]);
        assert!(matches!(result,
            Err(TerminalAuthorityPolicyBuildError::CompilerIntrinsicRowIsReserved(actual))
            if actual == intrinsic));
    }
}

#[test]
fn mask_policy_epoch_and_commitment_bind_reviewed_identity() {
    let policy = current_terminal_authority_policy();
    let identity = policy.identity();
    assert_eq!(identity.version(), 16);
    assert_eq!(
        identity,
        terminal_authority_policy_with_rows(vec![])
            .unwrap()
            .identity()
    );
    let review = |physical| {
        TerminalAuthorityClosureReviewReceipt::from_reviewed_leaves(
            [3; 32],
            target::TargetProfile::LinuxX64.native_target(),
            SelectedProviderPlanFacts::default().identity_digest(),
            physical,
            None,
            vec![],
            &terminal_psi::TerminalIdentityTable::default(),
        )
        .unwrap()
    };
    let current = review(identity);
    let old_epoch = TerminalAuthorityPolicyIdentity::from_parts(
        TERMINAL_AUTHORITY_POLICY_VERSION - 1,
        identity.commitment(),
    );
    assert_ne!(current.identity(), review(old_epoch).identity());
    let mut changed = identity.commitment();
    changed[0] ^= 1;
    let wrong_commitment =
        TerminalAuthorityPolicyIdentity::from_parts(TERMINAL_AUTHORITY_POLICY_VERSION, changed);
    assert_ne!(current.identity(), review(wrong_commitment).identity());
}

#[test]
fn device_backed_port_write_classifies_off_machine_transmit_alongside_port_io() {
    use TerminalAuthorityClass::*;
    use terminal_authority_receipts::{
        CheckedPhysicalTerminalMechanismIdentity, TerminalAuthorityClosureLeaf,
        TerminalAuthorityClosureLeafOrigin, TerminalAuthorityClosureReviewBuildError,
    };

    let target = target::TargetProfile::LinuxX64;
    let nic_tx_port = CheckedPhysicalTerminalMechanismIdentity::port_write(target, 0x0300);
    let serial_port = CheckedPhysicalTerminalMechanismIdentity::port_write(target, 0x03f8);

    // Device access still requires PortIo evidence: omitting PortIo rejects.
    for missing_port_io in [
        TerminalAuthorityDisposition::from_classes([]),
        TerminalAuthorityDisposition::from_classes([OffMachineNetworkTransmit]),
    ] {
        let error = terminal_authority_policy_with_rows(vec![TerminalAuthorityPolicyRow::new(
            nic_tx_port.into(),
            missing_port_io,
        )])
        .unwrap_err();
        assert_eq!(
            error,
            TerminalAuthorityPolicyBuildError::CheckedPortWriteRequiresPortIo(nic_tx_port.into())
        );
    }

    // A device-backed outbound port exercises PortIo + OffMachineNetworkTransmit
    // without HostNetworkStack, while a serial port exercises PortIo alone.
    let policy = terminal_authority_policy_with_rows(vec![
        TerminalAuthorityPolicyRow::new(
            nic_tx_port.into(),
            TerminalAuthorityDisposition::from_classes([PortIo, OffMachineNetworkTransmit]),
        ),
        TerminalAuthorityPolicyRow::new(
            serial_port.into(),
            TerminalAuthorityDisposition::from_classes([PortIo]),
        ),
    ])
    .unwrap();
    let nic_exercised = policy.classify(nic_tx_port).unwrap();
    assert!(nic_exercised.classes().contains(&PortIo));
    assert!(nic_exercised.classes().contains(&OffMachineNetworkTransmit));
    assert!(!nic_exercised.classes().contains(&HostNetworkStack));
    assert_eq!(policy.classify(serial_port).unwrap().classes(), &[PortIo]);

    // Receiver admission requires both PortIo and OffMachineNetworkTransmit for the
    // NIC port, and does not require HostNetworkStack.
    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    let requirement = identities.intern("PacketLink::send_frame");
    let origin = TerminalAuthorityClosureLeafOrigin::CheckedPhysical {
        machine: semantic_vocabulary::MachineId::new(1).unwrap(),
        operation: semantic_vocabulary::OperationId::new(2).unwrap(),
    };
    let make_leaf = |permitted| {
        TerminalAuthorityClosureLeaf::new(
            build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]),
            requirement,
            requirement,
            build_providers::plans::ProviderPlanDigest::from_digest([2; 32]),
            nic_tx_port.into(),
            origin,
            Some(nic_exercised.clone()),
            Some(permitted),
        )
    };
    assert!(
        make_leaf(TerminalAuthorityDisposition::from_classes([
            PortIo,
            OffMachineNetworkTransmit,
        ]))
        .is_ok()
    );
    assert_eq!(
        make_leaf(TerminalAuthorityDisposition::from_classes([PortIo])),
        Err(
            TerminalAuthorityClosureReviewBuildError::ExercisedAuthorityNotPermitted {
                class: OffMachineNetworkTransmit,
            }
        )
    );
    assert_eq!(
        make_leaf(TerminalAuthorityDisposition::from_classes([
            OffMachineNetworkTransmit
        ])),
        Err(
            TerminalAuthorityClosureReviewBuildError::ExercisedAuthorityNotPermitted {
                class: PortIo,
            }
        )
    );
}
