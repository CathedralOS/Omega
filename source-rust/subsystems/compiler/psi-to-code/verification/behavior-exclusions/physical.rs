// Support module for behavior-exclusions: checks physical authority class bans
// against the reviewed terminal authority closure receipt, failing closed on
// any unclassified leaf.

use crate::BehaviorExclusions;
use diagnostics::Diagnostic;

impl BehaviorExclusions {
    pub fn validate_physical_authority_closure(
        &self,
        closure_review: &terminal_authority_receipts::TerminalAuthorityClosureReviewReceipt,
    ) -> Result<(), Vec<Diagnostic>> {
        if self.physical_authority_classes().is_empty() {
            return Ok(());
        }
        let mut violations = Vec::new();
        for leaf in closure_review.leaves() {
            // An unclassified mechanism leaf cannot prove absence of any
            // excluded physical authority class, so we fail closed.
            let Some(exercised) = leaf.exercised() else {
                violations.push(format!(
                    "authority subject `{}` has no physical authority classification for mechanism {:?}; requested exclusions cannot be established",
                    closure_review
                        .identities()
                        .text(leaf.subject_identity())
                        .unwrap_or_default(),
                    leaf.mechanism(),
                ));
                continue;
            };
            for &class in exercised.classes() {
                if self.excludes_physical_authority_class(class) {
                    violations.push(format!(
                        "authority subject `{}` exercises excluded physical authority class {class:?} through mechanism {:?}",
                        closure_review
                            .identities()
                            .text(leaf.subject_identity())
                            .unwrap_or_default(),
                        leaf.mechanism(),
                    ));
                }
            }
        }
        if violations.is_empty() {
            return Ok(());
        }
        let mut diagnostics = vec![Diagnostic::error(
            "requested behavior exclusions could not be satisfied by the reviewed mechanism closure"
                .to_owned(),
        ).with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid)];
        diagnostics.extend(violations.into_iter().map(|message| {
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid)
        }));
        Err(diagnostics)
    }
}

#[cfg(test)]
mod tests {
    use crate::{BehaviorExclusion, BehaviorExclusions};
    use semantic_vocabulary::{
        MachineId, OperationId, TerminalAuthorityClass, TerminalAuthorityDisposition,
    };
    use terminal_authority_receipts::{
        CheckedPhysicalTerminalMechanismIdentity, TerminalAuthorityClosureLeaf,
        TerminalAuthorityClosureLeafOrigin, TerminalAuthorityClosureReviewReceipt,
        TerminalAuthorityPolicyIdentity,
    };

    fn port_closure(
        exercised: Option<TerminalAuthorityDisposition>,
    ) -> TerminalAuthorityClosureReviewReceipt {
        let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
        let requirement = identities.intern("PacketLink::send_frame");
        let identities = identities.build();
        let profile = target::TargetProfile::LinuxX64;
        let leaf = TerminalAuthorityClosureLeaf::new(
            build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]),
            requirement,
            requirement,
            build_providers::plans::ProviderPlanDigest::from_digest([2; 32]),
            CheckedPhysicalTerminalMechanismIdentity::port_write(profile, 0x0300).into(),
            TerminalAuthorityClosureLeafOrigin::CheckedPhysical {
                machine: MachineId::new(1).unwrap(),
                operation: OperationId::new(2).unwrap(),
            },
            exercised,
            None,
        )
        .unwrap();
        TerminalAuthorityClosureReviewReceipt::from_reviewed_leaves(
            [3; 32],
            profile.native_target(),
            build_providers::selections::SelectedProviderPlanFacts::default().identity_digest(),
            TerminalAuthorityPolicyIdentity::from_parts(15, [5; 32]),
            None,
            vec![leaf],
            &identities,
        )
        .unwrap()
    }

    fn exclude(class: TerminalAuthorityClass) -> BehaviorExclusions {
        BehaviorExclusions::from_selections([BehaviorExclusion::PhysicalAuthorityClass(class)])
    }

    #[test]
    fn device_backed_transmission_excludes_host_stack_but_refuses_off_machine_and_port_io() {
        use TerminalAuthorityClass::{HostNetworkStack, OffMachineNetworkTransmit, PortIo};

        let device_tx = port_closure(Some(TerminalAuthorityDisposition::from_classes([
            PortIo,
            OffMachineNetworkTransmit,
        ])));
        assert!(
            exclude(HostNetworkStack)
                .validate_physical_authority_closure(&device_tx)
                .is_ok()
        );
        let err = exclude(OffMachineNetworkTransmit)
            .validate_physical_authority_closure(&device_tx)
            .unwrap_err();
        assert!(
            err.iter().any(|diagnostic| diagnostic.refusal_kind
                == Some(diagnostics::RefusalKind::Native(
                    diagnostics::NativeRefusalKind::BehaviorExclusionInvalid,
                ))
                && diagnostic.message.contains(
                    "exercises excluded physical authority class OffMachineNetworkTransmit"
                )),
            "{err:?}"
        );
        let err = exclude(PortIo)
            .validate_physical_authority_closure(&device_tx)
            .unwrap_err();
        assert!(
            err.iter().any(|diagnostic| diagnostic.refusal_kind
                == Some(diagnostics::RefusalKind::Native(
                    diagnostics::NativeRefusalKind::BehaviorExclusionInvalid,
                ))
                && diagnostic
                    .message
                    .contains("exercises excluded physical authority class PortIo")),
            "{err:?}"
        );

        // Non-network device port (PortIo alone) satisfies both network exclusions.
        let serial = port_closure(Some(TerminalAuthorityDisposition::from_classes([PortIo])));
        assert!(
            exclude(HostNetworkStack)
                .validate_physical_authority_closure(&serial)
                .is_ok()
        );
        assert!(
            exclude(OffMachineNetworkTransmit)
                .validate_physical_authority_closure(&serial)
                .is_ok()
        );
        assert!(
            exclude(PortIo)
                .validate_physical_authority_closure(&serial)
                .is_err()
        );

        // Unclassified port write cannot satisfy any physical exclusion.
        let unclassified = port_closure(None);
        let err = exclude(HostNetworkStack)
            .validate_physical_authority_closure(&unclassified)
            .unwrap_err();
        assert!(
            err.iter().any(|diagnostic| diagnostic
                .message
                .contains("has no physical authority classification")),
            "{err:?}"
        );

        // In-memory recording (empty mechanism closure) satisfies all three exclusions.
        let recording = TerminalAuthorityClosureReviewReceipt::from_reviewed_leaves(
            [3; 32],
            target::TargetProfile::LinuxX64.native_target(),
            build_providers::selections::SelectedProviderPlanFacts::default().identity_digest(),
            TerminalAuthorityPolicyIdentity::from_parts(15, [5; 32]),
            None,
            vec![],
            &terminal_psi::TerminalIdentityTable::default(),
        )
        .unwrap();
        for class in [HostNetworkStack, OffMachineNetworkTransmit, PortIo] {
            assert!(
                exclude(class)
                    .validate_physical_authority_closure(&recording)
                    .is_ok()
            );
        }
    }
}
