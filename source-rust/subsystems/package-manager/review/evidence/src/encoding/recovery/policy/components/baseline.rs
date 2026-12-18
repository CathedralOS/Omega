// Support module recovering the composed `PackagePolicyBaseline` envelope, native bindings, boundary applications, authority disclosures, semantic dependencies, and restricted build requests.

use super::identity::{nominal, operator_coordinate, package, type_identity};
use super::reader::Reader;
use super::selected_providers::target;
use super::{
    Error, PackagePolicyRecoveryLimits, PackagePolicyRecoveryUsage, callable_policy, external,
    intrinsic, public_api, representation, selected_providers, terminal_permissions,
};
use crate::encoding::recovery::policy::identity::service;
use crate::encoding::{PACKAGE_POLICY_BASELINE_MAGIC, PACKAGE_POLICY_BASELINE_VERSION};
use crate::record::{
    PackagePolicyBaseline, PackagePolicyBoundaryApplicationDemand,
    PackagePolicyBoundaryApplicationRealization, PackagePolicyBoundaryApplications,
    PackagePolicyBoundaryRealization, PackagePolicyEvaluationSponsorLimits,
    PackagePolicyFilesystemSponsorLimits, PackagePolicyNativeBinding,
    PackagePolicyRestrictedBuildBounds, PackagePolicyRestrictedBuildGrant,
    PackagePolicyRestrictedBuildGrantRoot, PackagePolicyRestrictedBuildOperation,
    PackagePolicyRestrictedBuildRequest, PackagePolicySemanticDependency,
    PackagePolicySemanticDependencyConsumer, PackageReviewBoundaryApplication,
    PackageReviewBoundaryApplicationArgument, PackageReviewDangerousAuthority,
    PackageReviewDangerousAuthorityClass, PackageReviewDangerousAuthoritySlack,
    PackageReviewSemanticDependencyExposure, PackageReviewSemanticDependencyKind,
    PackageReviewSymbolicBoundaryApplicationArgument,
};

impl PackagePolicyBaseline {
    pub fn recover_canonical(
        bytes: &[u8],
        limits: PackagePolicyRecoveryLimits,
    ) -> Result<Self, Error> {
        Self::recover_canonical_with_usage(bytes, limits).map(|(policy, _)| policy)
    }

    pub(in crate::encoding::recovery) fn recover_canonical_with_usage(
        bytes: &[u8],
        limits: PackagePolicyRecoveryLimits,
    ) -> Result<(Self, PackagePolicyRecoveryUsage), Error> {
        let mut reader = Reader::new(bytes, limits)?;
        reader.literal(PACKAGE_POLICY_BASELINE_MAGIC)?;
        let schema_version = reader.u16()?;
        if schema_version != PACKAGE_POLICY_BASELINE_VERSION {
            return Err(Error::UnsupportedVersion);
        }
        let policy = Self {
            schema_version,
            package: package(&mut reader)?,
            target: selected_providers::target(&mut reader)?,
            public_api: public_api::public_api(&mut reader)?,
            callables: callable_policy::policy(&mut reader)?,
            selected_providers: selected_providers::policy(&mut reader)?,
            terminal_permissions: terminal_permissions::policy(&mut reader)?,
            representation: representation::policy(&mut reader)?,
            native_bindings: reader.sequence(1, native_binding)?,
            external_supplies: reader.sequence(1, external::policy)?,
            dangerous_capabilities: reader.sequence(1, dangerous_authority)?,
            slack_uses: reader.sequence(1, slack)?,
            semantic_dependencies: reader.sequence(1, semantic_dependency)?,
            boundary_applications: applications(&mut reader)?,
            restricted_build_requests: requests(&mut reader)?,
            service_audits: reader.sequence(1, service)?,
            component_assumptions: reader.sequence(1, component_assumption)?,
        };
        reader.finish()?;
        policy
            .validate_canonical_structure()
            .map_err(|_| Error::InvalidValue)?;
        // Re-encode the validated baseline into a scratch buffer bounded by `bytes.len()` and
        // require byte-for-byte equality so non-canonical inputs fail closed.
        reader.canonical_scratch(bytes.len())?;
        if policy
            .canonical_bytes_for_recovery(bytes.len())
            .map_err(|_| Error::NonCanonicalEncoding)?
            != bytes
        {
            return Err(Error::NonCanonicalEncoding);
        }
        Ok((policy, reader.usage()))
    }
}

fn component_assumption(
    reader: &mut Reader<'_>,
) -> Result<crate::record::PackagePolicyComponentAssumption, Error> {
    Ok(crate::record::PackagePolicyComponentAssumption {
        component: package(reader)?,
        assumption: reader.digest()?,
        bound_rows: reader.sequence(1, |reader| reader.string())?,
    })
}

fn native_binding(reader: &mut Reader<'_>) -> Result<PackagePolicyNativeBinding, Error> {
    use crate::record::PackagePolicyNativeApplication as Application;
    let application = super::tag!(reader => {
        0 => Application::Concrete(None),
        1 => Application::Concrete(Some(reader.string()?)),
        2 => Application::UnusedGeneric {
            declaration: reader.string()?,
            unbound_parameters: reader.sequence(8, |reader| reader.string())?,
            custom_calling_policy: reader.option(nominal)?,
            source_occurrence: reader.digest()?,
            evaluation: reader.digest()?,
        },
    });
    Ok(PackagePolicyNativeBinding {
        application,
        method: selected_providers::service_method(reader)?,
        binding: selected_providers::bindings::binding(reader)?,
    })
}

pub(in crate::encoding::recovery) fn applications(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyBoundaryApplications, Error> {
    Ok(PackagePolicyBoundaryApplications {
        demands: reader.sequence(1, |reader| {
            Ok(PackagePolicyBoundaryApplicationDemand {
                operator_coordinate: operator_coordinate(reader)?,
                producer_callable: nominal(reader)?,
                arguments: reader.sequence(9, |reader| {
                    Ok(super::tag!(reader => {
                        0 => PackageReviewSymbolicBoundaryApplicationArgument::TypeBinder {
                            requirement_binder_ordinal: reader.u32()?,
                            producer_binder_ordinal: reader.u32()?,
                        },
                    }))
                })?,
            })
        })?,
        realizations: reader.sequence(1, |reader| {
            Ok(PackagePolicyBoundaryApplicationRealization {
                operator_coordinate: operator_coordinate(reader)?,
                requirement_identity: reader.string()?,
                application: application(reader)?,
                selected_plan_index: reader.u32()?,
                realization: super::tag!(reader => {
                    0 => PackagePolicyBoundaryRealization::NongenericCheckedBody {
                        declaration: nominal(reader)?,
                        realization: nominal(reader)?,
                    },
                    1 => PackagePolicyBoundaryRealization::SpecializedCheckedBody {
                        declaration: nominal(reader)?,
                        template: nominal(reader)?,
                    },
                    2 => PackagePolicyBoundaryRealization::ExactCompilerIntrinsic {
                        execution: intrinsic::execution(reader)?,
                    },
                }),
            })
        })?,
    })
}

pub(in crate::encoding::recovery) fn application(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewBoundaryApplication, Error> {
    Ok(super::tag!(reader => {
        0 => PackageReviewBoundaryApplication::Empty,
        1 => PackageReviewBoundaryApplication::Exact(reader.sequence(1, |reader| {
            Ok(super::tag!(reader => {
                0 => PackageReviewBoundaryApplicationArgument::Type {
                    binder_ordinal: reader.u32()?,
                    type_identity: type_identity(reader)?,
                },
                1 => PackageReviewBoundaryApplicationArgument::Const {
                    binder_ordinal: reader.u32()?,
                    declared_carrier: type_identity(reader)?,
                    value_type: reader.string()?,
                    value_encoding: reader.string()?,
                },
            }))
        })?),
    }))
}

pub(in crate::encoding::recovery) fn dangerous_authority(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewDangerousAuthority, Error> {
    Ok(PackageReviewDangerousAuthority {
        class: authority_class(reader)?,
        service: service(reader)?,
    })
}

pub(in crate::encoding::recovery) fn slack(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewDangerousAuthoritySlack, Error> {
    Ok(PackageReviewDangerousAuthoritySlack {
        class: authority_class(reader)?,
        callable: nominal(reader)?,
        service: service(reader)?,
    })
}

pub(in crate::encoding::recovery) fn semantic_dependency(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicySemanticDependency, Error> {
    let consumer = match reader.byte()? {
        0 => PackagePolicySemanticDependencyConsumer::Callable(nominal(reader)?),
        1 => PackagePolicySemanticDependencyConsumer::PackageImplementation,
        2 => {
            return Ok(PackagePolicySemanticDependency::CarriedType {
                dependency: nominal(reader)?,
                supplier_sources:
                    source_provenance::PackageSourceConsumptionCommitment::from_retained_digest(
                        reader.digest()?,
                    ),
                exposure: exposure(reader)?,
            });
        }
        _ => return Err(Error::InvalidTag),
    };
    Ok(PackagePolicySemanticDependency::Declaration {
        consumer,
        dependency: nominal(reader)?,
        kind: super::tag!(reader => {
            0 => PackageReviewSemanticDependencyKind::NominalIdentity,
            1 => PackageReviewSemanticDependencyKind::Layout,
            2 => PackageReviewSemanticDependencyKind::OwnershipBehavior,
            3 => PackageReviewSemanticDependencyKind::AutomaticCleanup,
            4 => PackageReviewSemanticDependencyKind::AutomaticCleanupMachine,
        }),
        exposure: exposure(reader)?,
    })
}

pub(in crate::encoding::recovery::policy::components::baseline) fn exposure(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewSemanticDependencyExposure, Error> {
    Ok(super::tag!(reader => {
        0 => PackageReviewSemanticDependencyExposure::PrivateImplementation,
        1 => PackageReviewSemanticDependencyExposure::PublicInterface,
    }))
}

pub(in crate::encoding::recovery) fn authority_class(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewDangerousAuthorityClass, Error> {
    use PackageReviewDangerousAuthorityClass as Class;
    Ok(super::tag!(reader => {
        0 => Class::Filesystem,
        1 => Class::MachineControl,
        2 => Class::PortIo,
        3 => Class::InterruptControl,
        4 => Class::InterruptEntry,
        5 => Class::RootMemory,
        6 => Class::Process,
        7 => Class::ConsumerAudit,
        8 => Class::Network,
        9 => Class::NativeImageLoad,
        10 => Class::ForeignCodeExecution,
    }))
}

// Minimum wire-byte counts per element used to bound sequence pre-allocation before decoding:
// - `REQUEST_MINIMUM_BYTES`: operation tag (1) + two grant counts (8+8) + bounds (11) + two option tags (1+1).
// - `GRANT_MINIMUM_BYTES`: root tag (1) + narrowed bool (1) + captured bool (1).
// - `REQUIRED_OUTPUT_MINIMUM_BYTES`: 8-byte length prefix.
pub(in crate::encoding::recovery::policy::components::baseline) const REQUEST_MINIMUM_BYTES: usize =
    1 + 8 + 8 + 11 + 1 + 1;
pub(in crate::encoding::recovery::policy::components::baseline) const GRANT_MINIMUM_BYTES: usize =
    3;
pub(in crate::encoding::recovery::policy::components::baseline) const REQUIRED_OUTPUT_MINIMUM_BYTES: usize = 8;

fn datagram_peer(reader: &mut Reader<'_>) -> Result<build_consent::BuildNetworkPeer, Error> {
    let address = reader.string()?.parse().map_err(|_| Error::InvalidValue)?;
    let maximum = u16::try_from(reader.u32()?).map_err(|_| Error::InvalidValue)?;
    let peer =
        build_consent::BuildNetworkPeer::new(address, maximum).map_err(|_| Error::InvalidValue)?;
    // The serialized disposition classes must match what `peer` itself requires, never widen or narrow them.
    if terminal_permissions::disposition(reader)?.classes() != peer.physical_authority() {
        return Err(Error::InvalidValue);
    }
    Ok(peer)
}

pub(in crate::encoding::recovery) fn request(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyRestrictedBuildRequest, Error> {
    let operation = super::tag!(reader => {
        3 => PackagePolicyRestrictedBuildOperation::SendDatagram { peer: datagram_peer(reader)? },
        4 => PackagePolicyRestrictedBuildOperation::ReceiveDatagram { peer: datagram_peer(reader)? },
        0 => PackagePolicyRestrictedBuildOperation::ScopedFilesystemExecution,
        1 => PackagePolicyRestrictedBuildOperation::UnscopedFilesystemExecution,
        2 => PackagePolicyRestrictedBuildOperation::ProgramLaunch(Box::new(
            build_consent::RestrictedProgramLaunch {
                logical_path: reader.string()?,
                image_sha256: reader.digest()?,
                readable: reader.sequence(REQUIRED_OUTPUT_MINIMUM_BYTES, Reader::bytes)?,
                writable: reader.sequence(REQUIRED_OUTPUT_MINIMUM_BYTES, Reader::bytes)?,
                timeout_ms: reader.u64()?,
            },
        )),
    });
    Ok(PackagePolicyRestrictedBuildRequest {
        operation,
        read_grants: reader.sequence(GRANT_MINIMUM_BYTES, grant)?,
        write_grants: reader.sequence(GRANT_MINIMUM_BYTES, grant)?,
        bounds: bounds(reader)?,
        build_execution_profile: reader.option(target)?,
        selected_target_profile: reader.option(target)?,
    })
}

pub(in crate::encoding::recovery) fn grant(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyRestrictedBuildGrant, Error> {
    Ok(PackagePolicyRestrictedBuildGrant {
        root: super::tag!(reader => {
            0 => PackagePolicyRestrictedBuildGrantRoot::SourceInventory,
            1 => PackagePolicyRestrictedBuildGrantRoot::StagedOutput,
            2 => PackagePolicyRestrictedBuildGrantRoot::Other(reader.u32()?),
        }),
        narrowed: reader.boolean()?,
        captured: reader.boolean()?,
    })
}

pub(in crate::encoding::recovery) fn bounds(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyRestrictedBuildBounds, Error> {
    Ok(PackagePolicyRestrictedBuildBounds {
        filesystem_sponsor_limits: reader.option(|reader| {
            Ok(PackagePolicyFilesystemSponsorLimits {
                maximum_entries: reader.u64()?,
                maximum_total_logical_bytes: reader.u64()?,
                maximum_object_extent: reader.u64()?,
            })
        })?,
        evaluation_sponsor_limits: reader.option(|reader| {
            Ok(PackagePolicyEvaluationSponsorLimits {
                work_budget: reader.u64()?,
                maximum_build_log_bytes: reader.u64()?,
                maximum_filesystem_operation_attempts: reader.u64()?,
                maximum_live_filesystem_handles: reader.u64()?,
                maximum_live_cells: reader.u64()?,
                maximum_live_text_bytes: reader.u64()?,
                maximum_result_cells: reader.u64()?,
                maximum_result_text_bytes: reader.u64()?,
            })
        })?,
        required_outputs: {
            let (count, mut ends) =
                reader.sequence_buffer::<usize>(REQUIRED_OUTPUT_MINIMUM_BYTES)?;
            let mut bytes = Vec::new();
            for _ in 0..count {
                reader.bytes_into(&mut bytes)?;
                ends.push(bytes.len());
            }
            crate::record::PackagePolicyRequiredOutputs::from_parts(bytes, ends)
        },
        artifact_only: reader.boolean()?,
    })
}

pub(in crate::encoding::recovery) fn requests(
    reader: &mut Reader<'_>,
) -> Result<Vec<PackagePolicyRestrictedBuildRequest>, Error> {
    reader.sequence(REQUEST_MINIMUM_BYTES, request)
}
