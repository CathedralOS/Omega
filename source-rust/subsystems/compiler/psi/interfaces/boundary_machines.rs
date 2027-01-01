// Boundary machine declarations, execution kinds, calling-ABI/result checks, content-conservation guarantees, and ID lookup.

use crate::TerminalIdentityIndex;
use crate::{
    CrashRouteBucket, RetainedBorrowCustody, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralPlaceDeclaration, ValueDeclaration,
};
use semantic_vocabulary::{
    BoundaryMachineId, ContentAlgebra, ContentConservation, ContentProjectionExpression,
    ContentProjectionIdentity, Proposition, ScalarType, ServiceId, StructuralDomainId,
    StructuralTypeId, ValueId,
};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralDomainRequirement {
    pub argument_index: u32,
    pub path: Vec<crate::StructuralPathSegment>,
    pub domain: StructuralDomainId,
}

impl StructuralDomainRequirement {
    /// Memberships required on the complete value at each declared structural formal.
    pub fn declared_roots(
        parameters: &[StructuralParameterDeclaration],
    ) -> impl Iterator<Item = Self> + '_ {
        parameters.iter().flat_map(|formal| {
            formal.qualifications.iter().map(move |domain| Self {
                argument_index: formal.position,
                path: Vec::new(),
                domain: *domain,
            })
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ScalarDomainRequirement {
    pub argument_index: u32,
    pub domain: semantic_vocabulary::ScalarDomainId,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryStructuralResultDeclaration {
    pub structural_type: StructuralTypeId,
    pub multiplicity: StructuralMultiplicity,
    pub qualifications: Vec<StructuralDomainId>,
    pub projected_qualifications: Vec<crate::StructuralPathQualification>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundaryMachineResult {
    Unit,
    Scalar(semantic_vocabulary::QualifiedScalarType),
    Structural(BoundaryStructuralResultDeclaration),
}

impl BoundaryMachineResult {
    pub fn accepts_provider_result(
        &self,
        result: &crate::TerminalMachineResult,
        requirement: TerminalIdentityIndex,
        declaration: Option<&crate::NominalDeclarationIdentity>,
        domains: &[crate::StructuralDomainDeclaration],
    ) -> bool {
        match (self, result) {
            (Self::Structural(expected), crate::TerminalMachineResult::Structural(result)) => {
                expected.structural_type == result.structural_type
                    && expected.multiplicity == result.multiplicity
                    && result
                        .qualifications
                        .iter()
                        .all(|domain| expected.qualifications.contains(domain))
                    && expected.qualifications.iter().all(|domain| {
                        domains.iter().any(|domain_declaration| {
                            domain_declaration.id == *domain
                                && domain_declaration.carrier == expected.structural_type
                                && domain_declaration
                                    .missing_membership_requirements(
                                        domains,
                                        &result.qualifications,
                                    )
                                    .is_some_and(|missing| {
                                        missing.into_iter().all(|required| {
                                            required.establishment_routes.is_none()
                                                || required.authorizes_boundary_requirement(
                                                    requirement,
                                                    declaration,
                                                )
                                        })
                                    })
                        })
                    })
                    && expected
                        .projected_qualifications
                        .iter()
                        .all(|row| result.projected_qualifications.contains(row))
            }
            _ => self.matches_machine_result(result),
        }
    }

    pub fn matches_machine_result(&self, result: &crate::TerminalMachineResult) -> bool {
        match (self, result) {
            (Self::Unit, crate::TerminalMachineResult::Unit) => true,
            (Self::Scalar(expected), crate::TerminalMachineResult::Scalar(result)) => {
                *expected == result.value_type()
            }
            (Self::Structural(_), crate::TerminalMachineResult::Structural(result)) => {
                self.matches_structural_result(result)
            }
            _ => false,
        }
    }

    pub fn matches_structural_result(&self, result: &crate::StructuralResultDeclaration) -> bool {
        let Self::Structural(expected) = self else {
            return false;
        };
        expected.structural_type == result.structural_type
            && expected.multiplicity == result.multiplicity
            && expected.qualifications == result.qualifications
            && expected.projected_qualifications == result.projected_qualifications
    }

    pub fn matches_operation_result(&self, result: &crate::OperationResult) -> bool {
        match (self, result) {
            (Self::Unit, crate::OperationResult::Unit) => true,
            (Self::Scalar(expected), crate::OperationResult::Scalar(result)) => {
                *expected == result.value_type()
            }
            (Self::Structural(expected), crate::OperationResult::Structural(result)) => {
                expected.structural_type == result.structural_type
                    && expected.multiplicity == result.multiplicity
                    && expected.qualifications == result.qualifications
                    && expected.projected_qualifications == result.projected_qualifications
            }
            _ => false,
        }
    }

    pub const fn scalar(&self) -> Option<ScalarType> {
        match self {
            Self::Scalar(scalar) => Some(scalar.scalar_type),
            Self::Unit | Self::Structural(_) => None,
        }
    }

    pub const fn structural(&self) -> Option<StructuralTypeId> {
        match self {
            Self::Structural(result) => Some(result.structural_type),
            Self::Unit | Self::Scalar(_) => None,
        }
    }

    pub const fn is_unit(&self) -> bool {
        matches!(self, Self::Unit)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundaryParameterKind {
    Scalar,
    Structural,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundaryDeclarationRole {
    Callable,
    ContractEvidence,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryReferenceOutput {
    pub destination: BoundaryReferenceDestination,
    pub path: Vec<crate::StructuralPathSegment>,
    pub access: crate::StructuralAccess,
    pub dependencies: Vec<BoundaryLifetimeDependency>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundaryReferenceDestination {
    Parameter(u32),
}

/// A declaration-relative member in a public lifetime path, independent of a module’s local IDs.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LifetimeMember {
    Field(std::sync::Arc<str>),
    Case(std::sync::Arc<str>),
    AllElements,
    Referent,
    FixedIndex(u64),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundaryLifetimeDependency<P = crate::StructuralPathSegment> {
    Referent {
        argument_index: u32,
        access: crate::StructuralAccess,
    },
    Stored {
        argument_index: u32,
        path: Vec<P>,
        access: crate::StructuralAccess,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryMachineDeclaration {
    pub id: BoundaryMachineId, // 1-based dense ID in `ProgramInterfaces::boundary_machines`.
    pub declaration: Option<CheckedBoundaryCallable>, // Present when backed by a checked callable or compiler-owned primitive.
    pub numeric_intrinsic: Option<numerics::intrinsics::NumericIntrinsic>,
    pub role: BoundaryDeclarationRole,
    pub kind: semantic_vocabulary::BoundaryRequirementKind,
    pub completion: semantic_vocabulary::BoundaryCompletion,
    pub unconditional_termination: bool,
    pub identity: TerminalIdentityIndex,
    pub owner: crate::NominalDeclarationIdentity,
    pub attachment: Option<StructuralTypeId>,
    pub parameter_order: Vec<BoundaryParameterKind>, // Length must equal `scalar_parameters.len() + structural_parameters.len()`.
    pub scalar_parameters: Vec<ScalarType>,
    /// Strictly increasing 0-based indices into `scalar_parameters` whose
    /// declared classification is `ScalarSecrecy::Secret`. Empty when every
    /// scalar parameter is public.
    pub scalar_secret_parameters: Vec<u32>,
    pub crash_routes: Vec<CrashRouteBucket>,
    pub structural_parameters: Vec<StructuralParameterDeclaration>,
    pub result: BoundaryMachineResult,
    /// Declared logical lifetime membership, independent of spatial
    /// containment in an input. `None` leaves the frontier unavailable;
    /// an empty input group promises a caller-chosen provider result.
    pub result_lifetimes: Option<Vec<crate::DeclaredResultLifetime>>,
    pub requires: Vec<StructuralDomainRequirement>,
    pub normal_qualifications: Vec<StructuralDomainRequirement>,
    pub scalar_domain_requirements: Vec<ScalarDomainRequirement>,
    pub membership_requires: Vec<crate::RuntimeDomainMembership>,
    pub membership_ensures: Vec<crate::RuntimeDomainMembership>,
    pub scalar_requires: Vec<Proposition>,
    pub scalar_ensures: Vec<Proposition>,
    pub reference_outputs: Vec<BoundaryReferenceOutput>,
    pub program_local_root_introductions: Vec<ProgramLocalRootIntroductionSchema>,
    pub content_guarantees: Vec<BoundaryContentGuarantee>,
    pub fixed_service_reach: Vec<ServiceId>,
    /// Installation substitutes this requirement's exact selected row;
    /// the published ceiling bounds that row rather than contributing it.
    pub service_reach_is_installation_bound: bool,
    pub owning_service: Option<ServiceId>,
    pub published_service_ceiling: Vec<ServiceId>,
    /// The entries every admitted implementation may arrive at before
    /// returning: the requirement's written `invokes`, where omission
    /// means none. Strictly increasing, no parent closure.
    pub published_synchronous_entries: Vec<ServiceId>,
}

impl BoundaryMachineDeclaration {
    /// Returns the declared secrecy of the `index`-th scalar parameter.
    pub fn scalar_parameter_secrecy(&self, index: usize) -> semantic_vocabulary::ScalarSecrecy {
        let Ok(ordinal) = u32::try_from(index) else {
            return semantic_vocabulary::ScalarSecrecy::Public;
        };
        if self
            .scalar_secret_parameters
            .binary_search(&ordinal)
            .is_ok()
        {
            semantic_vocabulary::ScalarSecrecy::Secret
        } else {
            semantic_vocabulary::ScalarSecrecy::Public
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CheckedBoundaryCallable {
    pub service_declaration: [u8; 32], // 32-byte commitment of the owning service declaration.
    pub source: crate::CheckedMachineDeclaration,
    pub execution: CheckedBoundaryExecution,
    pub method_arguments: Vec<crate::ClosedReachArgument>, // Closed static arguments in parameter-ordinal order.
    /// Explicit static-callback operational delegations authored on this boundary
    /// (`[suspends, blocks, Trap, Abort, terminates_divergence]`). Each axis records
    /// whether the boundary has a fixed independent contribution (`concrete`) and
    /// sorted indices into `method_arguments` for delegated callbacks (`parameters`).
    pub operational_dependencies:
        Option<Box<[crate::effect_contracts::ContractDependency<bool, Vec<u32>>; 5]>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CheckedBoundaryExecution {
    Provider,
    /// Exact sealed numeric declaration, realized by the selected target table.
    NumericPrimitive,
    /// Immutable snapshot of the layout-policy argument issued for this invocation.
    LayoutTargetFacts,
    OwnedActivation(language_core::sealed_intrinsics::ActivationOperation),
    /// The actual primitive remains distinct from the public requirement.
    HostedPrimitive {
        operation: language_core::sealed_intrinsics::HostedOperation,
        requirement: semantic_vocabulary::BoundaryMachineId,
    },
    AccessView,
    CoreResident(language_core::sealed_intrinsics::CoreResidentOperation),
    CoreResidentPinnedFieldMut {
        owner: semantic_vocabulary::StructuralTypeId,
        field: semantic_vocabulary::StructuralFieldId,
    },
    CoreEach(language_core::sealed_intrinsics::CoreEachOperation),
    StaticInterruptInstall,
    StaticInterruptContext,
    StaticInterruptBeginCompletion,
    StaticInterruptFinishCompletion,
    StaticInterruptArrivalFrame,
    AlphaConsoleReadByte,
    AlphaConsoleWriteByte,
}

impl CheckedBoundaryExecution {
    pub const fn static_interrupt_operation(
        self,
    ) -> Option<language_core::static_interrupts::StaticInterruptOperation> {
        use language_core::static_interrupts::StaticInterruptOperation;
        match self {
            Self::StaticInterruptInstall => Some(StaticInterruptOperation::Install),
            Self::StaticInterruptContext => Some(StaticInterruptOperation::Context),
            Self::StaticInterruptBeginCompletion => Some(StaticInterruptOperation::BeginCompletion),
            Self::StaticInterruptFinishCompletion => {
                Some(StaticInterruptOperation::FinishCompletion)
            }
            Self::StaticInterruptArrivalFrame => Some(StaticInterruptOperation::ArrivalFrame),
            Self::Provider
            | Self::NumericPrimitive
            | Self::LayoutTargetFacts
            | Self::OwnedActivation(_)
            | Self::HostedPrimitive { .. }
            | Self::CoreResident(_)
            | Self::CoreResidentPinnedFieldMut { .. }
            | Self::CoreEach(_)
            | Self::AccessView
            | Self::AlphaConsoleReadByte
            | Self::AlphaConsoleWriteByte => None,
        }
    }

    pub const fn compiler_owned(self) -> bool {
        !matches!(self, Self::Provider)
    }

    pub const fn placement_operation(self) -> Option<crate::TerminalAccessLifecycleOperation> {
        match self {
            Self::Provider
            | Self::NumericPrimitive
            | Self::LayoutTargetFacts
            | Self::OwnedActivation(_)
            | Self::HostedPrimitive { .. }
            | Self::CoreResident(_)
            | Self::CoreResidentPinnedFieldMut { .. }
            | Self::CoreEach(_)
            | Self::StaticInterruptInstall
            | Self::StaticInterruptContext
            | Self::StaticInterruptBeginCompletion
            | Self::StaticInterruptFinishCompletion
            | Self::StaticInterruptArrivalFrame
            | Self::AlphaConsoleReadByte
            | Self::AlphaConsoleWriteByte => None,
            Self::AccessView => Some(crate::TerminalAccessLifecycleOperation::View),
        }
    }
}

impl CheckedBoundaryCallable {
    /// A closed requirement keeps its source application while physical
    /// calling uses the original declaration and the same static tuple.
    /// Neither a common template nor a common runtime shape is sufficient.
    pub fn matches_calling_abi(
        &self,
        identities: &crate::TerminalIdentityTable,
        abi: &semantic_vocabulary::CallingAbiIdentity,
    ) -> Result<bool, String> {
        let text = |index| {
            identities
                .text(index)
                .filter(|value| !value.is_empty())
                .ok_or_else(|| "boundary calling correspondence lost a source identity".to_owned())
        };
        let Some(application) = &self.source.specialization else {
            return Ok(self.method_arguments.is_empty()
                && abi.requirement_identity.as_ref() == text(self.source.callable)?);
        };
        if application.capture.is_some()
            || application.template != application.template_entry
            || abi.requirement_identity.as_ref() != text(application.template_callable)?
            || !application_identity::type_identity::closed_requirement_matches_calling_abi(
                text(self.source.semantic_declaration)?,
                text(application.template_semantic_declaration)?,
                text(application.template.identity())?,
                text(self.source.callable)?,
                abi,
            )
            .map_err(|reason| reason.to_string())?
        {
            return Ok(false);
        }
        let mut abi_index = 0_usize;
        for (ordinal, argument) in self.method_arguments.iter().enumerate() {
            if let Some(operand) = abi.operands.get(abi_index)
                && usize::try_from(operand.ordinal).ok() == Some(ordinal)
            {
                use semantic_vocabulary::CallingOperandKind;
                let matches = match (argument, operand.kind) {
                    (crate::ClosedReachArgument::Type(index), CallingOperandKind::Type)
                    | (
                        crate::ClosedReachArgument::Const(index),
                        CallingOperandKind::Const | CallingOperandKind::Value,
                    )
                    | (
                        crate::ClosedReachArgument::Conformance { identity: index, .. },
                        CallingOperandKind::Implementation,
                    ) => identities.text(*index) == Some(operand.identity.as_ref()),
                    (
                        crate::ClosedReachArgument::Machine { identity, .. },
                        CallingOperandKind::Machine,
                    ) => identities
                        .text(*identity)
                        .map(|declared| {
                            application_identity::type_identity::machine_operand_matches_declaration(
                                &operand.identity,
                                declared,
                            )
                        })
                        .transpose()
                        .map_err(|reason| reason.to_string())?
                        .unwrap_or(false),
                    _ => false,
                };
                if !matches {
                    return Ok(false);
                }
                abi_index += 1;
            } else if !matches!(argument, crate::ClosedReachArgument::Machine { .. }) {
                return Ok(false);
            }
        }
        if abi_index != abi.operands.len() {
            return Ok(false);
        }
        let arguments = self
            .method_arguments
            .iter()
            .map(|argument| {
                use application_identity::conformance_identity::MachineOperandSelectionIdentity;
                match argument {
                    crate::ClosedReachArgument::Type(index) => Ok(
                        MachineOperandSelectionIdentity::Type(std::sync::Arc::from(text(*index)?)),
                    ),
                    crate::ClosedReachArgument::Const(index) => Ok(
                        MachineOperandSelectionIdentity::Const(std::sync::Arc::from(text(*index)?)),
                    ),
                    crate::ClosedReachArgument::Machine { identity, .. } => {
                        Ok(MachineOperandSelectionIdentity::Machine(
                            std::sync::Arc::from(text(*identity)?),
                        ))
                    }
                    crate::ClosedReachArgument::Conformance { identity, .. } => {
                        Ok(MachineOperandSelectionIdentity::Conformance(
                            std::sync::Arc::from(text(*identity)?),
                        ))
                    }
                    _ => Err(
                        "boundary calling needs a complete type, value, machine or conformance tuple"
                            .to_owned(),
                    ),
                }
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(
            application_identity::conformance_identity::requirement_application_commitment(
                text(application.template_callable)?,
                &arguments,
            )? == application.commitment,
        )
    }

    pub fn same_identity_as(
        &self,
        module: &crate::TerminalModule,
        other: &Self,
        other_module: &crate::TerminalModule,
    ) -> bool {
        let identities = &module.identities;
        let other_identities = &other_module.identities;
        let same_execution = match (self.execution, other.execution) {
            (
                CheckedBoundaryExecution::HostedPrimitive {
                    operation,
                    requirement,
                },
                CheckedBoundaryExecution::HostedPrimitive {
                    operation: other_operation,
                    requirement: other_requirement,
                },
            ) => {
                operation == other_operation
                    && module
                        .boundary_machine(requirement)
                        .zip(other_module.boundary_machine(other_requirement))
                        .is_some_and(|(left, right)| {
                            left.kind == crate::BoundaryRequirementKind::Trait
                                && right.kind == crate::BoundaryRequirementKind::Trait
                                && left
                                    .declaration
                                    .as_ref()
                                    .zip(right.declaration.as_ref())
                                    .is_some_and(|(left, right)| {
                                        left.execution == CheckedBoundaryExecution::Provider
                                            && right.execution == CheckedBoundaryExecution::Provider
                                            && left.source.same_identity_as(
                                                identities,
                                                &right.source,
                                                other_identities,
                                            )
                                    })
                        })
            }
            (CheckedBoundaryExecution::HostedPrimitive { .. }, _)
            | (_, CheckedBoundaryExecution::HostedPrimitive { .. }) => false,
            (left, right) => left == right,
        };
        self.source
            .same_identity_as(identities, &other.source, other_identities)
            && self.service_declaration == other.service_declaration
            && same_execution
            && self.method_arguments.len() == other.method_arguments.len()
            && self
                .method_arguments
                .iter()
                .zip(&other.method_arguments)
                .all(|(left, right)| left.same_identity_as(identities, right, other_identities))
    }
}

impl BoundaryMachineDeclaration {
    /// The public contract observed for this actual external operation.
    /// Admission validates any primitive link before execution consumes it.
    pub const fn external_completion_requirement(&self) -> semantic_vocabulary::BoundaryMachineId {
        match &self.declaration {
            Some(declaration) => {
                if let CheckedBoundaryExecution::HostedPrimitive { requirement, .. } =
                    declaration.execution
                {
                    requirement
                } else {
                    self.id
                }
            }
            None => self.id,
        }
    }
}

impl BoundaryMachineDeclaration {
    /// The declared reach (fixed reach and published ceiling) that a
    /// supply of this requirement's owning service needs its own
    /// permission for. The owning service is left out because that supply
    /// performs it. This is a host-permission projection, never a ceiling:
    /// the owner is catalogue ownership and stays outside the explicit
    /// ceiling unless authored there, so an empty result says nothing
    /// about whether the declared ceiling is empty.
    pub fn reach_beyond_owning_supply(&self) -> impl Iterator<Item = ServiceId> + '_ {
        self.fixed_service_reach
            .iter()
            .chain(&self.published_service_ceiling)
            .copied()
            .filter(move |service| Some(*service) != self.owning_service)
    }

    pub fn requires_checked_result(
        &self,
        domains: &[crate::StructuralDomainDeclaration],
        scalar_domains: &[crate::ScalarDomainDeclaration],
    ) -> bool {
        // A promise can forward an owned input claim or require a checked
        // realization. An opaque native call may only issue its own claims.
        if self.membership_ensures.iter().any(|row| {
            let crate::RuntimeDomainMembership::Scalar { domain, .. } = row else {
                return false;
            };
            scalar_domains
                .iter()
                .find(|row| row.id == *domain)
                .is_none_or(|domain| {
                    domain
                        .required_domain_closure(scalar_domains)
                        .is_none_or(|closure| {
                            closure.into_iter().any(|node| {
                                node.establishment_routes.is_some()
                                    && !node.authorizes_boundary_requirement(
                                        self.identity,
                                        self.declaration.as_ref().map(|row| &row.source.state),
                                    )
                            })
                        })
                })
        }) {
            return true;
        }
        let result_domains = (match &self.result {
            BoundaryMachineResult::Structural(result) => Some(result),
            BoundaryMachineResult::Unit | BoundaryMachineResult::Scalar(_) => None,
        })
        .into_iter()
        .flat_map(|result| {
            result.qualifications.iter().chain(
                result
                    .projected_qualifications
                    .iter()
                    .map(|row| &row.domain),
            )
        })
        .chain(self.membership_ensures.iter().filter_map(|row| match row {
            crate::RuntimeDomainMembership::Structural { domain, .. } => Some(domain),
            crate::RuntimeDomainMembership::Scalar { .. } => None,
        }));
        let mut consumed_qualifications: Option<Vec<StructuralDomainId>> = None;
        let mut consumes_qualification = |required: StructuralDomainId| {
            let consumed = consumed_qualifications.get_or_insert_with(|| {
                let mut ids = Vec::new();
                for (position, parameter) in self.structural_parameters.iter().enumerate() {
                    if parameter.access != crate::StructuralAccess::Owned {
                        continue;
                    }
                    for domain in parameter
                        .qualifications
                        .iter()
                        .chain(
                            parameter
                                .projected_qualifications
                                .iter()
                                .filter(|row| {
                                    !row.path.contains(&crate::StructuralPathSegment::Referent)
                                })
                                .map(|row| &row.domain),
                        )
                        .chain(
                            self.requires
                                .iter()
                                .filter(|row| {
                                    usize::try_from(row.argument_index).ok() == Some(position)
                                        && !row
                                            .path
                                            .contains(&crate::StructuralPathSegment::Referent)
                                })
                                .map(|row| &row.domain),
                        )
                    {
                        if let Some(closure) = domains
                            .iter()
                            .find(|declaration| declaration.id == *domain)
                            .and_then(|declaration| declaration.required_domain_closure(domains))
                        {
                            ids.extend(closure.into_iter().map(|node| node.id));
                        }
                    }
                }
                if ids.len() > 1 && !ids.windows(2).all(|pair| pair[0] < pair[1]) {
                    if !ids.is_sorted() {
                        ids.sort_unstable();
                    }
                    ids.dedup();
                }
                ids
            });
            let Some(&first) = consumed.first() else {
                return false;
            };
            if required < first {
                return false;
            }
            if required == first {
                return true;
            }
            let last_index = consumed.len() - 1;
            let last = consumed[last_index];
            if required > last {
                return false;
            }
            if required == last {
                return true;
            }
            if last_index <= 1 {
                return false;
            }
            consumed[1..last_index].binary_search(&required).is_ok()
        };
        result_domains.into_iter().any(|domain| {
            domains
                .iter()
                .find(|declaration| declaration.id == *domain)
                .is_none_or(|declaration| {
                    declaration
                        .required_domain_closure(domains)
                        .is_none_or(|required| {
                            required.into_iter().any(|node| {
                                (node.id != declaration.id && node.content_projection.is_some())
                                    || (node.establishment_routes.is_some()
                                        && !node.authorizes_boundary_requirement(
                                            self.identity,
                                            self.declaration
                                                .as_ref()
                                                .map(|callable| &callable.source.state),
                                        )
                                        && !self
                                            .declaration
                                            .as_ref()
                                            .and_then(|callable| {
                                                callable.source.specialization.as_ref()
                                            })
                                            .is_some_and(|spec| {
                                                node.establishment_routes.as_ref().is_some_and(
                                                    |routes| {
                                                        routes.iter().any(|route| {
                                                            matches!(
                                                                route,
                                                                crate::StructuralEstablishmentRoute::BoundaryRequirement {
                                                                    requirement_identity,
                                                                    ..
                                                                } if *requirement_identity
                                                                    == spec.template_callable
                                                            )
                                                        })
                                                    },
                                                )
                                            })
                                        && (node.content_projection.is_none()
                                            || !consumes_qualification(node.id)))
                            })
                        })
                })
        })
    }

    pub fn has_valid_parameter_order(&self) -> bool {
        self.parameter_order.len()
            == self.scalar_parameters.len() + self.structural_parameters.len()
            && self
                .parameter_positions(BoundaryParameterKind::Scalar)
                .count()
                == self.scalar_parameters.len()
    }

    pub fn parameter_positions(
        &self,
        kind: BoundaryParameterKind,
    ) -> impl Iterator<Item = usize> + '_ {
        self.parameter_order
            .iter()
            .enumerate()
            .filter_map(move |(position, found)| (*found == kind).then_some(position))
    }

    /// Structural input places occupy the first coordinates in the public
    /// contract. The normal result follows them and has no entry contents.
    pub fn structural_contract_result(
        &self,
    ) -> Option<(semantic_vocabulary::PlaceId, StructuralTypeId)> {
        let structural_type = self.result.structural()?;
        Some((
            semantic_vocabulary::PlaceId::new(
                u64::try_from(self.structural_parameters.len())
                    .ok()?
                    .checked_add(1)?,
            )?,
            structural_type,
        ))
    }

    pub fn scalar_contract_result(&self) -> Option<ValueDeclaration> {
        let BoundaryMachineResult::Scalar(qualified) = self.result else {
            return None;
        };
        Some(ValueDeclaration {
            id: ValueId::new(
                u64::try_from(self.scalar_parameters.len())
                    .ok()?
                    .checked_add(1)?,
            )?,
            scalar_type: qualified.scalar_type,
            qualifications: Default::default(),
            secrecy: qualified.secrecy,
        })
    }

    pub fn scalar_contract_parameters(&self) -> Option<Vec<ValueDeclaration>> {
        self.scalar_parameters
            .iter()
            .enumerate()
            .map(|(position, scalar_type)| {
                Some(ValueDeclaration {
                    id: ValueId::new(u64::try_from(position).ok()?.checked_add(1)?)?,
                    scalar_type: *scalar_type,
                    qualifications: Default::default(),
                    secrecy: semantic_vocabulary::ScalarSecrecy::Public,
                })
            })
            .collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentConservationGuarantee {
    pub report_fingerprint: u64,
    pub structural_places: Vec<StructuralPlaceDeclaration>,
    pub conservation: ContentConservation,
}

impl ContentConservationGuarantee {
    /// Reconstruct the report from the law and the actual structural formal and result coordinates.
    pub fn from_declaration(
        law: &ContentConservation,
        parameters: &[StructuralParameterDeclaration],
        result: Option<semantic_vocabulary::PlaceId>,
    ) -> Result<Self, &'static str> {
        use semantic_vocabulary::{ContentPlaceVersion, StructuralPlaceKind};
        let mut structural_places = Vec::new();
        law.try_for_each_projection(|_, subject| {
            let id = subject.root;
            let kind = match subject.version {
                ContentPlaceVersion::Entry => {
                    let parameter = StructuralParameterDeclaration::find_by_place(parameters, id)
                        .ok_or(
                        "boundary content input is not its declared structural parameter",
                    )?;
                    StructuralPlaceKind::Parameter {
                        position: parameter.position,
                    }
                }
                ContentPlaceVersion::Current if result == Some(id) => StructuralPlaceKind::Result,
                ContentPlaceVersion::Current => {
                    return Err("boundary content output is not its declared structural result");
                }
            };
            structural_places.push(StructuralPlaceDeclaration { id, kind });
            Ok(())
        })?;
        if structural_places.len() > 1
            && !structural_places
                .windows(2)
                .all(|pair| pair[0].id < pair[1].id)
        {
            if !structural_places.is_sorted() {
                structural_places.sort_unstable();
            }
            structural_places.dedup();
            // After deduping identical `(id, kind)` pairs, any remaining
            // duplicate `id` means one place claimed conflicting roles (e.g. both Parameter and Result).
            if structural_places
                .windows(2)
                .any(|pair| pair[0].id == pair[1].id)
            {
                return Err("boundary content root has conflicting declaration roles");
            }
        }
        let report_fingerprint = law
            .report_fingerprint(|id| {
                let first = structural_places.first()?;
                if id < first.id {
                    return None;
                }
                if id == first.id {
                    return Some(first.kind);
                }
                let last_index = structural_places.len() - 1;
                let last = &structural_places[last_index];
                if id > last.id {
                    return None;
                }
                if id == last.id {
                    return Some(last.kind);
                }
                if last_index <= 1 {
                    return None;
                }
                if let Some(slot) = id
                    .get()
                    .checked_sub(1)
                    .and_then(|slot| usize::try_from(slot).ok())
                    && let Some(row) = structural_places.get(slot)
                    && row.id == id
                {
                    return Some(row.kind);
                }
                let offset = structural_places[1..last_index]
                    .binary_search_by_key(&id, |row| row.id)
                    .ok()?;
                Some(structural_places[1 + offset].kind)
            })
            .ok_or("boundary content guarantee lost its complete structural-place declaration")?;
        Ok(Self {
            report_fingerprint,
            structural_places,
            conservation: law.clone(),
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundaryContentGuarantee {
    Conservation(ContentConservationGuarantee),
    RetainedBorrow(RetainedBorrowCustody),
}

impl BoundaryContentGuarantee {
    /// Reconstruct the authored laws with the verified structural parameter
    /// and result coordinates of this callable.
    pub fn from_contract(contract: &crate::MachineContract) -> Result<Vec<Self>, &'static str> {
        let result = contract.result.structural().map(|result| result.place);
        let mut guarantees = Vec::new();
        for clause in &contract.ensures {
            if let Proposition::ContentConservation(law) = &clause.proposition {
                let report = ContentConservationGuarantee::from_declaration(
                    law,
                    &contract.structural_parameters,
                    result,
                )?;
                guarantees.push(Self::Conservation(report));
            }
        }
        if guarantees.len() > 1 && !guarantees.is_sorted() {
            guarantees.sort_unstable();
        }
        Ok(guarantees)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProgramLocalRootIntroductionSchema {
    pub argument_index: u32,
    pub source_parameter_position: u32,
    pub qualification: StructuralDomainId,
    pub carrier: StructuralTypeId,
    pub projection: ContentProjectionIdentity,
    pub algebra: ContentAlgebra,
    pub capacity: ContentProjectionExpression,
    pub compatibility_report_identity: u64,
}

// Fast-path 1-based dense indexing (`id - 1`) before falling back to binary/linear lookup.
pub fn find_boundary_machine(
    declarations: &[BoundaryMachineDeclaration],
    id: BoundaryMachineId,
) -> Option<&BoundaryMachineDeclaration> {
    if let Some(slot) = usize::try_from(id.get())
        .ok()
        .and_then(|value| value.checked_sub(1))
        && let Some(declaration) = declarations.get(slot)
        && declaration.id == id
        && (slot == 0 || declarations[slot - 1].id < id)
    {
        return Some(declaration);
    }
    crate::find_by_identity(declarations, id, |declaration| declaration.id)
}
