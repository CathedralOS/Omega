// Closed generic reach applications, specialization telescopes, forwarded calls, and template contract commitments.

use crate::TerminalIdentityIndex;
use crate::digest_encoder::DomainDigestEncoder;
use crate::effect_contracts::{
    ContractDependency, PortableWriteEntry, PortableWriteFrameDependency,
    PortableWriteFrameMapping, PortableWriteFrameTarget, WriteFrameBinderMapping,
    WriteFrameDependency, WriteFrameTarget, validate_published_write_frame_dependency,
};
use semantic_vocabulary::{MachineId, ServiceId, StructuralFieldId};

pub type ClosedWriteFrameDependency = WriteFrameDependency<StructuralFieldId>;

// @Volatile: Domain tag `omega.machine-template-binder-bounds.v2\0` binds each
// machine binder's effect/crash/termination upper bounds and sorted canonical
// service identity strings before chaining into `template_contract_commitment`.
/// The template publishes each binder's admissible reach, independently of
/// the callable chosen for this application. Use the service identities
/// rather than their module-local coordinates in the commitment.
pub fn closed_reach_template_commitment<'parameter, 'identity>(
    base: [u8; 32],
    parameters: impl IntoIterator<Item = &'parameter ClosedReachParameter>,
    suspension: &ContractDependency<bool, Vec<u32>>,
    blocking: &ContractDependency<bool, Vec<u32>>,
    crashes: &[ContractDependency<bool, Vec<u32>>; 2],
    termination: &ContractDependency<bool, Vec<u32>>,
    write_frame: &ClosedWriteFrameDependency,
    service_identity: impl Fn(ServiceId) -> Option<&'identity str>,
    write_path: impl Fn(u32, &[StructuralFieldId]) -> Result<PortableWriteEntry, &'static str>,
) -> Result<[u8; 32], &'static str> {
    let mut bounds = None;
    let mut parameter_count = 0;
    for parameter in parameters {
        let position = parameter_count;
        parameter_count += 1;
        let ClosedReachParameter::Machine(binding) = parameter else {
            continue;
        };
        let digest = bounds.get_or_insert_with(|| {
            let mut digest = DomainDigestEncoder::new(b"omega.machine-template-binder-bounds.v2\0");
            digest.raw(&base);
            digest
        });
        digest.len(position);
        digest.byte(u8::from(binding.upper_bound_may_suspend));
        digest.byte(u8::from(binding.upper_bound_may_block));
        digest.byte(u8::from(binding.upper_bound_crashes[0]));
        digest.byte(u8::from(binding.upper_bound_crashes[1]));
        digest.byte(u8::from(binding.upper_bound_terminates));
        digest.byte(u8::from(binding.upper_bound.is_some()));
        if let Some(services) = &binding.upper_bound {
            let mut identities = services
                .iter()
                .map(|&service| {
                    service_identity(service)
                        .filter(|identity| !identity.is_empty())
                        .ok_or("closed reach bound has no exact service identity")
                })
                .collect::<Result<Vec<_>, _>>()?;
            if identities.len() > 1 && !identities.is_sorted() {
                identities.sort_unstable();
            }
            digest.len(identities.len());
            for identity in identities {
                digest.bytes(identity.as_bytes());
            }
        }
    }
    validate_published_write_frame_dependency(write_frame, parameter_count)?;
    let portable_write_frame: PortableWriteFrameDependency = match write_frame {
        None => None,
        Some(term) => {
            let mut concrete = term
                .concrete
                .iter()
                .map(|(formal, fields)| write_path(*formal, fields))
                .collect::<Result<Vec<_>, _>>()?;
            if concrete.len() > 1 {
                if !concrete.is_sorted() {
                    concrete.sort_unstable();
                }
                concrete.dedup();
            }
            let mut projections = term
                .parameters
                .iter()
                .map(|projection| match projection {
                    WriteFrameBinderMapping::Invoked { binder } => {
                        Ok(PortableWriteFrameMapping::Invoked { binder: *binder })
                    }
                    WriteFrameBinderMapping::Formal {
                        binder,
                        callee_formal,
                        target,
                    } => {
                        let target = match target {
                            WriteFrameTarget::Opaque => PortableWriteFrameTarget::Opaque,
                            WriteFrameTarget::Exact { formal, fields } => {
                                PortableWriteFrameTarget::Exact(write_path(*formal, fields)?)
                            }
                            WriteFrameTarget::Whole { formal, fields } => {
                                PortableWriteFrameTarget::Whole(write_path(*formal, fields)?)
                            }
                        };
                        Ok(PortableWriteFrameMapping::Formal {
                            binder: *binder,
                            callee_formal: *callee_formal,
                            target,
                        })
                    }
                })
                .collect::<Result<Vec<_>, &'static str>>()?;
            if projections.len() > 1 {
                if !projections.is_sorted() {
                    projections.sort_unstable();
                }
                projections.dedup();
            }
            Some(ContractDependency {
                concrete,
                parameters: projections,
            })
        }
    };
    crate::effect_contracts::template_contract_commitment(
        bounds.map_or(base, DomainDigestEncoder::finish),
        parameter_count,
        suspension,
        blocking,
        crashes,
        termination,
        &portable_write_frame,
    )
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedReachApplication {
    pub template_identity: TerminalIdentityIndex,
    pub template_base_commitment: [u8; 32],
    pub template_commitment: [u8; 32],
    pub suspension_dependency: crate::effect_contracts::ContractDependency<bool, Vec<u32>>,
    pub blocking_dependency: crate::effect_contracts::ContractDependency<bool, Vec<u32>>,
    /// Per-cause crash dependency terms indexed by `[Trap, Abort]`.
    pub crash_dependencies: [crate::effect_contracts::ContractDependency<bool, Vec<u32>>; 2],
    /// Divergence dependency term (`concrete == true` means `NotGuaranteed`;
    /// `concrete == false` means `Terminates` conditioned on `parameters`).
    pub termination_dependency: crate::effect_contracts::ContractDependency<bool, Vec<u32>>,
    /// Write-frame dependency term over static callback binders (`None` is ceiling).
    pub write_frame_dependency: ClosedWriteFrameDependency,
    pub specialization_commitment: [u8; 32],
    pub parameter_kinds: Vec<u8>,
    pub telescope: Vec<ClosedReachParameter>, // Indexed after any `capture.telescope` prefix in binder order.
    pub capture: Option<ClosedReachCapture>,
    pub reach_dependency: crate::effect_contracts::ContractDependency<Vec<ServiceId>, Vec<u32>>,
    pub calls: Vec<ClosedReachCall>,
    pub forwarded_calls: Vec<ClosedForwardedCall>,
    pub forwarded_boundary_calls: Vec<ClosedForwardedBoundaryCall>,
}

/// A call to another specialized generic machine that forwards one or more of
/// this machine's static machine binders into the callee's telescope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedForwardedCall {
    pub site: crate::CallSite,
    pub callee: MachineId,
    /// Strictly increasing by callee binder position: `(callee_binder, caller_binder)`.
    pub bindings: Vec<(u32, u32)>,
}

/// A boundary call that forwards one or more of this machine's static machine
/// binders into a delegated boundary's `CheckedBoundaryCallable::method_arguments`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedForwardedBoundaryCall {
    pub site: crate::CallSite,
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    /// Strictly increasing by boundary `method_arguments` index: `(boundary_arg, caller_binder)`.
    pub bindings: Vec<(u32, u32)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedReachCapture {
    pub template_identity: TerminalIdentityIndex,
    pub template_base_commitment: [u8; 32],
    pub template_commitment: [u8; 32],
    pub suspension_dependency: crate::effect_contracts::ContractDependency<bool, Vec<u32>>,
    pub blocking_dependency: crate::effect_contracts::ContractDependency<bool, Vec<u32>>,
    pub crash_dependencies: [crate::effect_contracts::ContractDependency<bool, Vec<u32>>; 2],
    pub termination_dependency: crate::effect_contracts::ContractDependency<bool, Vec<u32>>,
    pub write_frame_dependency: ClosedWriteFrameDependency,
    pub specialization_commitment: [u8; 32],
    pub parameter_kinds: Vec<u8>,
    pub telescope: Vec<ClosedReachParameter>,
}

impl ClosedReachApplication {
    fn captured_parameters(&self) -> &[ClosedReachParameter] {
        self.capture
            .as_ref()
            .map_or(&[], |capture| capture.telescope.as_slice())
    }

    pub fn parameter_count(&self) -> usize {
        self.captured_parameters().len() + self.telescope.len()
    }

    /// The capture prefix and the method's own parameters share binder positions.
    pub fn parameters(&self) -> impl Iterator<Item = &ClosedReachParameter> {
        self.captured_parameters().iter().chain(&self.telescope)
    }

    pub fn parameter(&self, position: u32) -> Option<&ClosedReachParameter> {
        let captured = self.captured_parameters();
        let index = position as usize;
        if index < captured.len() {
            captured.get(index)
        } else {
            self.telescope.get(index - captured.len())
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClosedReachParameter {
    Type {
        argument: std::sync::Arc<str>,
    },
    Const {
        argument: application_identity::const_value::CanonicalConstValue,
    },
    Proposition {
        argument: std::sync::Arc<str>,
    },
    Machine(ClosedReachMachineBinding),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedReachMachineBinding {
    pub nominal_requirement: Option<std::sync::Arc<str>>,
    pub requirement_parameter_kinds: Vec<u8>,
    pub requirement_arguments: Vec<TerminalIdentityIndex>,
    /// Omission defers to the selected callable. An empty row is an explicit bound.
    pub upper_bound: Option<Vec<ServiceId>>,
    pub upper_bound_may_suspend: bool,
    pub upper_bound_may_block: bool,
    /// Per-cause crash permission upper bounds indexed by `[Trap, Abort]`.
    /// `crashes none` is `[false, false]`; omitted `crashes` (deferred) is
    /// `[true, true]`.
    pub upper_bound_crashes: [bool; 2],
    /// Whether the requirement unconditionally promises `terminates`.
    pub upper_bound_terminates: bool,
    pub selected_may_suspend: bool,
    pub selected_may_block: bool,
    /// Per-cause crash publication of the selected callee (`[Trap, Abort]`).
    pub selected_crashes: [bool; 2],
    /// Whether the selected callee publishes `terminates`.
    pub selected_terminates: bool,
    pub selected_identity: TerminalIdentityIndex,
    pub selected_contract_commitment: [u8; 32],
    pub selected_reach: Vec<ServiceId>,
    pub selected_writes: crate::PublishedWriteFrame,
    pub callee: Option<MachineId>,
    pub schema: Option<ClosedReachSchema>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedReachSchema {
    pub template_identity: TerminalIdentityIndex,
    pub template_commitment: [u8; 32],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedReachCall {
    pub site: semantic_vocabulary::InvocationSite,
    pub binder: u32,
    pub application: Option<ClosedReachCallApplication>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedReachCallApplication {
    pub callee: MachineId,
    pub specialization_commitment: [u8; 32],
    pub arguments: Vec<ClosedReachArgument>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClosedReachArgument {
    Type(TerminalIdentityIndex),
    Const(TerminalIdentityIndex),
    Proposition(TerminalIdentityIndex),
    Machine {
        identity: TerminalIdentityIndex,
        contract_commitment: [u8; 32],
    },
    Conformance {
        identity: TerminalIdentityIndex,
        value: TerminalIdentityIndex,
    },
}

impl ClosedReachArgument {
    /// Resolve an already selected body in this module. The caller supplies
    /// its local code ID; never search for another implementation that fits.
    pub fn checked_body<'a>(
        &self,
        module: &'a crate::TerminalModule,
        selected: MachineId,
    ) -> Option<&'a crate::TerminalMachine> {
        let Self::Machine {
            identity,
            contract_commitment,
        } = self
        else {
            return None;
        };
        let body = module.machine(selected)?;
        body.declaration
            .as_ref()?
            .matches_selection(*identity, contract_commitment)
            .then_some(body)
    }

    pub fn same_identity_as(
        &self,
        identities: &crate::TerminalIdentityTable,
        other: &Self,
        other_identities: &crate::TerminalIdentityTable,
    ) -> bool {
        let (left, right) = match (self, other) {
            (Self::Type(left), Self::Type(right))
            | (Self::Const(left), Self::Const(right))
            | (Self::Proposition(left), Self::Proposition(right)) => (*left, *right),
            (
                Self::Machine {
                    identity: left,
                    contract_commitment: left_contract,
                },
                Self::Machine {
                    identity: right,
                    contract_commitment: right_contract,
                },
            ) if left_contract == right_contract => (*left, *right),
            (
                Self::Conformance {
                    identity: left,
                    value: left_value,
                },
                Self::Conformance {
                    identity: right,
                    value: right_value,
                },
            ) => {
                return identities
                    .text(*left)
                    .zip(other_identities.text(*right))
                    .is_some_and(|(left, right)| !left.is_empty() && left == right)
                    && identities
                        .text(*left_value)
                        .zip(other_identities.text(*right_value))
                        .is_some_and(|(left, right)| !left.is_empty() && left == right);
            }
            _ => return false,
        };
        identities
            .text(left)
            .zip(other_identities.text(right))
            .is_some_and(|(left, right)| !left.is_empty() && left == right)
    }
}
