/*
We derive and replay the domain-separated coverage identities that join each
canonical Terminal boundary-operator demand to its selected-plan and
role-specific realization companion. We keep `OperatorApplicationCoverageRef`
free of duplicated demand or companion payloads so native physical children can
retain compact, independently reconstructible references without claiming
realization authority on their own.
*/

use super::realization::{
    BoundaryApplicationRealization, BoundaryApplicationRealizationCompanion,
    TerminalBoundaryApplicationRealizations,
};
use semantic_vocabulary::OperationId;
use terminal_psi::{
    BoundaryApplication, BoundaryApplicationArgument, TerminalBoundaryApplicationDemand,
    TerminalBoundaryApplicationDemands,
};

const COVERAGE_IDENTITY_DOMAIN: &[u8] = b"omega.d29-operator-application-coverage.blake3.v1\0";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryApplicationCoverageIdentity([u8; 32]);

impl BoundaryApplicationCoverageIdentity {
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct OperatorApplicationCoverageRef {
    terminal: terminal_psi::TerminalPsiIdentity,
    terminal_operation: OperationId,
    coverage: BoundaryApplicationCoverageIdentity,
}

impl OperatorApplicationCoverageRef {
    pub const fn terminal(&self) -> terminal_psi::TerminalPsiIdentity {
        self.terminal
    }

    pub const fn terminal_operation(&self) -> OperationId {
        self.terminal_operation
    }

    pub const fn coverage(&self) -> BoundaryApplicationCoverageIdentity {
        self.coverage
    }
}

impl TerminalBoundaryApplicationRealizations {
    pub fn coverage_references(
        &self,
        demands: &TerminalBoundaryApplicationDemands,
    ) -> Result<Vec<OperatorApplicationCoverageRef>, &'static str> {
        self.validate_for_demands(demands)?;
        Ok(demands
            .rows()
            .iter()
            .zip(self.rows())
            .map(|(demand, realization)| OperatorApplicationCoverageRef {
                terminal: demands.terminal_psi(),
                terminal_operation: demand.terminal_operation(),
                coverage: coverage_identity(demands.terminal_psi(), demand, realization),
            })
            .collect())
    }

    pub(crate) fn matches_coverage_references_validated(
        &self,
        demands: &TerminalBoundaryApplicationDemands,
        expected: &[OperatorApplicationCoverageRef],
    ) -> bool {
        if expected.len() != demands.rows().len() {
            return false;
        }
        let terminal = demands.terminal_psi();
        demands.rows().iter().zip(self.rows()).zip(expected).all(
            |((demand, realization), actual)| {
                actual.terminal == terminal
                    && actual.terminal_operation == demand.terminal_operation()
                    && actual.coverage == coverage_identity(terminal, demand, realization)
            },
        )
    }
}

fn coverage_identity(
    terminal: terminal_psi::TerminalPsiIdentity,
    demand: &TerminalBoundaryApplicationDemand,
    companion: &BoundaryApplicationRealizationCompanion,
) -> BoundaryApplicationCoverageIdentity {
    let mut digest = wire::digest_encoder::DomainDigestEncoder::new(COVERAGE_IDENTITY_DOMAIN);
    digest.u16(terminal.vocabulary_marker.get());
    digest.raw(terminal.program_fingerprint.as_bytes());
    digest.u64(demand.terminal_operation().get());
    hash_bytes(
        &mut digest,
        &demand
            .requirement()
            .declaration()
            .identity()
            .0
            .to_le_bytes(),
    );
    hash_bytes(&mut digest, demand.requirement().overload().as_bytes());
    encode_application(&mut digest, demand.application());
    match companion.selected_plan_digest() {
        Some(plan) => {
            digest.byte(0);
            digest.raw(plan);
        }
        None => digest.byte(1),
    }
    encode_realization(&mut digest, companion.realization());
    BoundaryApplicationCoverageIdentity(digest.finish())
}

fn encode_application(
    digest: &mut wire::digest_encoder::DomainDigestEncoder,
    application: &BoundaryApplication,
) {
    match application {
        BoundaryApplication::Empty => digest.byte(0),
        BoundaryApplication::Exact(arguments) => {
            digest.byte(1);
            digest.u64(arguments.len() as u64);
            for argument in arguments {
                match argument {
                    BoundaryApplicationArgument::Type {
                        binder_ordinal,
                        type_identity,
                    } => {
                        digest.byte(0);
                        digest.raw(&binder_ordinal.to_le_bytes());
                        hash_bytes(digest, &type_identity.identity().0.to_le_bytes());
                    }
                    BoundaryApplicationArgument::Const {
                        binder_ordinal,
                        declared_carrier,
                        value_type,
                        value_encoding,
                    } => {
                        digest.byte(1);
                        digest.raw(&binder_ordinal.to_le_bytes());
                        hash_bytes(digest, &declared_carrier.identity().0.to_le_bytes());
                        hash_bytes(digest, value_type.as_bytes());
                        hash_bytes(digest, value_encoding.as_bytes());
                    }
                }
            }
        }
    }
}

fn encode_realization(
    digest: &mut wire::digest_encoder::DomainDigestEncoder,
    realization: &BoundaryApplicationRealization,
) {
    match realization {
        BoundaryApplicationRealization::NativeBinding {
            receipt,
            contract,
            calling,
        } => {
            digest.byte(3);
            digest.raw(receipt);
            digest.raw(contract);
            digest.raw(calling);
        }
        BoundaryApplicationRealization::NongenericCheckedBody {
            realization_machine,
            realization_state,
            realization_contract_commitment,
        } => {
            digest.byte(0);
            hash_bytes(digest, &realization_machine.identity().0.to_le_bytes());
            hash_bytes(digest, &realization_state.identity().0.to_le_bytes());
            digest.raw(realization_contract_commitment);
        }
        BoundaryApplicationRealization::SpecializedCheckedBody {
            realization_template,
            realization_machine,
            realization_state,
            specialization_commitment,
            realization_contract_commitment,
        } => {
            digest.byte(1);
            hash_bytes(digest, &realization_template.identity().0.to_le_bytes());
            hash_bytes(digest, &realization_machine.identity().0.to_le_bytes());
            hash_bytes(digest, &realization_state.identity().0.to_le_bytes());
            digest.raw(specialization_commitment);
            digest.raw(realization_contract_commitment);
        }
        BoundaryApplicationRealization::ExactCompilerIntrinsic { execution } => {
            digest.byte(2);
            digest.raw(&native_intrinsics::compiler_intrinsic_execution_identity_bytes(*execution));
        }
    }
}

fn hash_bytes(digest: &mut wire::digest_encoder::DomainDigestEncoder, bytes: &[u8]) {
    digest.bytes(bytes);
}

#[cfg(test)]
mod tests {
    use crate::{
        BoundaryApplicationRealization, BoundaryApplicationRealizationCompanion,
        TerminalBoundaryApplicationCoverage, TerminalBoundaryApplicationRealizations,
    };
    use semantic_vocabulary::OperationId;
    use terminal_psi::{
        BoundaryApplication, BoundaryOperatorRequirement, NominalDeclarationIdentity,
        TerminalBoundaryApplicationDemand, TerminalBoundaryApplicationDemands,
    };

    fn terminal() -> terminal_psi::TerminalPsiIdentity {
        terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([7; 32]),
        }
    }

    fn call_demands() -> (OperationId, TerminalBoundaryApplicationDemands) {
        let operation = OperationId::new(1).unwrap();
        let demand = TerminalBoundaryApplicationDemand::new(
            operation,
            BoundaryOperatorRequirement::new(
                NominalDeclarationIdentity::new(terminal_psi::TerminalIdentityIndex(1)),
                "operator::call()->unit".to_owned(),
                None,
            )
            .unwrap(),
            BoundaryApplication::Empty,
        );
        let demands = TerminalBoundaryApplicationDemands::new(terminal(), vec![demand]).unwrap();
        (operation, demands)
    }

    #[test]
    fn coverage_identity_binds_operation_plan_and_role() {
        let (operation, demands) = call_demands();
        let checked = |plan| {
            BoundaryApplicationRealizationCompanion::new(
                operation,
                plan,
                BoundaryApplicationRealization::NongenericCheckedBody {
                    realization_machine: NominalDeclarationIdentity::new(
                        terminal_psi::TerminalIdentityIndex(2),
                    ),
                    realization_state: NominalDeclarationIdentity::new(
                        terminal_psi::TerminalIdentityIndex(3),
                    ),
                    realization_contract_commitment: [3; 32],
                },
            )
            .unwrap()
        };
        let first = TerminalBoundaryApplicationRealizations::new(&demands, vec![checked([1; 32])])
            .unwrap()
            .coverage_references(&demands)
            .unwrap();
        let changed =
            TerminalBoundaryApplicationRealizations::new(&demands, vec![checked([2; 32])])
                .unwrap()
                .coverage_references(&demands)
                .unwrap();
        assert_ne!(first[0].coverage(), changed[0].coverage());
    }

    #[test]
    fn coverage_identifies_the_exact_compiler_intrinsic() {
        use native_intrinsics::CompilerIntrinsicExecutionIdentity as Intrinsic;

        let (operation, demands) = call_demands();
        let coverage = |execution| {
            let realization = BoundaryApplicationRealizationCompanion::new(
                operation,
                [1; 32],
                BoundaryApplicationRealization::ExactCompilerIntrinsic { execution },
            )
            .unwrap();
            TerminalBoundaryApplicationRealizations::new(&demands, vec![realization])
                .unwrap()
                .coverage_references(&demands)
                .unwrap()[0]
                .coverage()
        };
        let install = terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall
            .static_interrupt_operation()
            .unwrap();
        assert_ne!(
            coverage(Intrinsic::StaticInterrupt(install)),
            coverage(Intrinsic::EmptyRunRelease)
        );
    }

    #[test]
    fn complete_coverage_distinguishes_exact_empty_from_external_absence() {
        let demands = TerminalBoundaryApplicationDemands::new(terminal(), Vec::new()).unwrap();
        let realizations =
            TerminalBoundaryApplicationRealizations::new(&demands, Vec::new()).unwrap();
        let coverage = TerminalBoundaryApplicationCoverage::new(demands, realizations).unwrap();
        coverage.validate_for_terminal(terminal()).unwrap();
        assert!(coverage.references().is_empty());
    }
}
