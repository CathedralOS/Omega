//! Bodyless calls keep their own declaration and completion contract.
//! Provider selection settles that requirement later; it does not replace this
//! identity with a named body or an implicit service receiver.

use arena::IdTable;
use semantic_vocabulary::{BoundaryCompletion, BoundaryMachineId, MachineId};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::{
    BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
    BoundaryStructuralResultDeclaration, CheckedBoundaryCallable, CheckedBoundaryExecution,
    StructuralDomainRequirement, TerminalCallableTermination, TerminalMachineResult,
    TerminalModule,
};

use crate::{Outcome, Signature};

#[derive(Debug, Clone)]
pub(crate) struct GeneratedAccessorBoundary {
    pub identity: String,
    pub owner_identity: String,
}

#[derive(Debug, Clone)]
pub(crate) struct BoundarySource {
    pub source: SymbolHandle,
    pub kind: semantic_vocabulary::BoundaryRequirementKind,
    pub owner: SymbolHandle,
    pub signature: Signature,
    pub envelope: crate::publication::reach::SourceEnvelope,
    pub completion: BoundaryCompletion,
    pub owning_service: Option<semantic_vocabulary::ServiceId>,
    pub declaration: crate::declare::BoundaryDeclarationSource,
    pub accessor: Option<GeneratedAccessorBoundary>,
    /// The requirement's formals and clause texts, for diagnostics only.
    pub names: crate::MachineNames,
}
#[derive(Debug, Clone, Default)]
pub(crate) struct BoundaryNamespace {
    pub rows: IdTable<BoundaryMachineId, BoundarySource>,
    zeroed_run_elements: Vec<Option<semantic_vocabulary::StructuralTypeId>>,
}
impl BoundaryNamespace {
    pub fn set_zeroed_run_element(
        &mut self,
        boundary: BoundaryMachineId,
        element: semantic_vocabulary::StructuralTypeId,
    ) {
        let index = boundary.get() as usize;
        if self.zeroed_run_elements.len() <= index {
            self.zeroed_run_elements.resize(index + 1, None);
        }
        self.zeroed_run_elements[index] = Some(element);
    }
    pub fn zeroed_run_element(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<semantic_vocabulary::StructuralTypeId> {
        self.zeroed_run_elements
            .get(boundary.get() as usize)
            .copied()
            .flatten()
    }
    pub fn row(&self, boundary: BoundaryMachineId) -> Option<&BoundarySource> {
        self.rows.get(boundary)
    }
    pub fn signature(&self, boundary: BoundaryMachineId) -> Option<&Signature> {
        Some(&self.row(boundary)?.signature)
    }
    pub fn completion(&self, boundary: BoundaryMachineId) -> Option<BoundaryCompletion> {
        Some(self.row(boundary)?.completion)
    }
    pub fn outcome(&self, boundary: BoundaryMachineId) -> Option<Outcome> {
        let source = self.row(boundary)?;
        let crash_routes = match &source.signature.crashes {
            crate::body::CrashCeiling::Authored(routes) => routes.clone(),
            crate::body::CrashCeiling::DeclaredNone => Vec::new(),
            crate::body::CrashCeiling::Inferred => return None,
        };
        Some(Outcome {
            operational: [source.envelope.suspends, source.envelope.blocks],
            completes_normally: matches!(source.completion, BoundaryCompletion::NormalReturn),
            crash_routes,
            service_reach: match &source.signature.reaches {
                crate::Ceiling::Authored(row) => row.clone(),
                crate::Ceiling::Inferred => return None,
            },
            synchronous_entries: match &source.signature.invokes {
                crate::Ceiling::Authored(row) => row.clone(),
                crate::Ceiling::Inferred => return None,
            },
        })
    }
    pub fn publish(
        &self,
        context: MachineId,
        signatures: &IdTable<MachineId, Signature>,
        outcomes: &IdTable<MachineId, Outcome>,
        records: &crate::lower::places::Records<'_>,
        callables: &crate::callables::CallableNamespace,
        services: &crate::publication::reach::ServiceMap,
        qualifications: &mut crate::qualifications::Qualifications,
        module: &mut TerminalModule,
        declarations: Option<&crate::read::Program<'_>>,
    ) -> Checked<()> {
        let foreign = |detail: &str| crate::publication::identity(context, detail);
        let refusal = |detail: &str| Refusal {
            site: terminal_check_tables::RefusalSite::Machine(context, Construct::Machine),
            reason: RefusalReason::Unsupported,
            source_span: None,
            detail: detail.to_owned(),
            obligation: None,
        };
        if !module.interfaces.boundary_machines.is_empty() {
            return Err(foreign("boundary declarations were already published"));
        }
        if self.rows.is_empty() {
            return Ok(());
        }
        qualifications.identities = std::mem::take(&mut module.identities).into_builder();
        for (id, source) in self.rows.iter() {
            let envelope = services.envelope(context, &source.envelope)?;
            let header = crate::lower::signature_header(
                context,
                &source.signature,
                signatures,
                outcomes,
                records,
                callables,
                self,
                qualifications,
            )?;
            if !header.proof.outcome_specific_ensures.is_empty() {
                return Err(refusal("boundary has an unsupported guarded guarantee"));
            }
            if !header.proof.erased_scalar_formals.is_empty()
                || !header.proof.erased_proof_formals.is_empty()
            {
                return Err(refusal("boundary needs retained erased actual lanes"));
            }
            let mut has_result_reference_sources = false;
            let result = match header.result {
                TerminalMachineResult::Unit => BoundaryMachineResult::Unit,
                TerminalMachineResult::Scalar(result) => {
                    BoundaryMachineResult::Scalar(result.value_type())
                }
                TerminalMachineResult::Structural(result) => {
                    has_result_reference_sources = !result.reference_sources.is_empty();
                    BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
                        structural_type: result.structural_type,
                        multiplicity: result.multiplicity,
                        qualifications: result.qualifications,
                        projected_qualifications: result.projected_qualifications,
                    })
                }
            };
            if let Some(accessor) = &source.accessor {
                let identity = qualifications.identities.intern(&accessor.identity);
                let owner = terminal_psi::NominalDeclarationIdentity::new(
                    qualifications.identities.intern(&accessor.owner_identity),
                );
                module
                    .interfaces
                    .boundary_machines
                    .push(BoundaryMachineDeclaration {
                        id,
                        identity,
                        owner,
                        declaration: None,
                        numeric_intrinsic: None,
                        role: BoundaryDeclarationRole::Callable,
                        kind: source.kind,
                        completion: source.completion,
                        unconditional_termination: true,
                        attachment: None,
                        parameter_order: header.parameter_order,
                        scalar_parameters: header
                            .scalar_parameters
                            .iter()
                            .map(|parameter| parameter.scalar_type)
                            .collect(),
                        crash_routes: Vec::new(),
                        structural_parameters: header.structural_parameters,
                        result,
                        result_reference_regions: Vec::new(),
                        result_lifetimes: Some(Vec::new()),
                        requires: Vec::new(),
                        normal_qualifications: Vec::new(),
                        scalar_domain_requirements: Vec::new(),
                        membership_requires: Vec::new(),
                        membership_ensures: Vec::new(),
                        scalar_requires: Vec::new(),
                        scalar_ensures: Vec::new(),
                        reference_outputs: Vec::new(),
                        program_local_root_introductions: Vec::new(),
                        content_guarantees: Vec::new(),
                        service_reach_is_installation_bound: false,
                        fixed_service_reach: Vec::new(),
                        owning_service: None,
                        published_service_ceiling: Vec::new(),
                        published_synchronous_entries: Vec::new(),
                    });
                continue;
            }
            let declaration = crate::declare::provider_declaration(
                declarations.map(|source| source.typed),
                &qualifications.domain_sources,
                &source.declaration,
                &source.signature,
                &header.proof,
                &envelope,
                services,
                &module.types.structural_types,
                &mut qualifications.identities,
            )
            .map_err(foreign)?;
            let mut scalar_domain_requirements = Vec::new();
            for (index, parameter) in header.scalar_parameters.iter().enumerate() {
                for domain in qualifications.members(context, parameter.qualifications)? {
                    scalar_domain_requirements.push(terminal_psi::ScalarDomainRequirement {
                        argument_index: u32::try_from(index)
                            .map_err(|_| foreign("boundary scalar formal ordinal overflow"))?,
                        domain: *domain,
                    });
                }
            }
            let requires =
                StructuralDomainRequirement::declared_roots(&header.structural_parameters)
                    .collect();
            let execution = if let Some(reader) = declarations {
                match reader.typed.sealed_callable(source.source) {
                Some(language_core::sealed_intrinsics::SealedIntrinsic::EmptyRunRelease) => {
                    CheckedBoundaryExecution::EmptyRunRelease
                }
                Some(language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
                    language_core::sealed_intrinsics::CompilerPrimitive::RunPartition(operation),
                )) => CheckedBoundaryExecution::RunPartition(operation),
                Some(language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
                    language_core::sealed_intrinsics::CompilerPrimitive::RunSlice(operation),
                )) => CheckedBoundaryExecution::RunSlice(operation),
                Some(language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
                    language_core::sealed_intrinsics::CompilerPrimitive::ByteRun(operation),
                )) => CheckedBoundaryExecution::ByteRun(operation),
                Some(language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
                    language_core::sealed_intrinsics::CompilerPrimitive::ZeroedRun,
                )) => {
                    let element = self
                        .zeroed_run_element(id)
                        .ok_or_else(|| foreign("zeroed run lost its element structural type"))?;
                    CheckedBoundaryExecution::ZeroedRun { element }
                }
                Some(language_core::sealed_intrinsics::SealedIntrinsic::OwnedActivation(
                    operation,
                )) => CheckedBoundaryExecution::OwnedActivation(operation),
                Some(language_core::sealed_intrinsics::SealedIntrinsic::StaticInterrupt(
                    operation,
                )) => match operation {
                    language_core::static_interrupts::StaticInterruptOperation::Install => {
                        CheckedBoundaryExecution::StaticInterruptInstall
                    }
                    language_core::static_interrupts::StaticInterruptOperation::Context => {
                        CheckedBoundaryExecution::StaticInterruptContext
                    }
                    language_core::static_interrupts::StaticInterruptOperation::BeginCompletion => {
                        CheckedBoundaryExecution::StaticInterruptBeginCompletion
                    }
                    language_core::static_interrupts::StaticInterruptOperation::FinishCompletion => {
                        CheckedBoundaryExecution::StaticInterruptFinishCompletion
                    }
                    language_core::static_interrupts::StaticInterruptOperation::ArrivalFrame => {
                        CheckedBoundaryExecution::StaticInterruptArrivalFrame
                    }
                },
                Some(language_core::sealed_intrinsics::SealedIntrinsic::LayoutTargetFacts) => {
                    CheckedBoundaryExecution::LayoutTargetFacts
                }
                Some(
                    language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement,
                ) => CheckedBoundaryExecution::NumericPrimitive,
                Some(language_core::sealed_intrinsics::SealedIntrinsic::HostedPrimitive(
                    operation,
                )) => {
                    let machine = reader
                        .typed
                        .machine_by_symbol(source.source)
                        .ok_or_else(|| foreign("hosted primitive lost its declaration"))?;
                    let requirement = reader
                        .typed
                        .machine_trait_conformances(machine)
                        .iter()
                        .find_map(|edge| {
                            crate::source_state::machine::resolve_satisfied_declaration(
                                reader.typed,
                                machine,
                                edge,
                            )
                        })
                        .ok_or_else(|| foreign("hosted primitive lost its requirement"))?
                        .symbol();
                    let requirement = self
                        .rows
                        .iter()
                        .find_map(|(id, row)| (row.source == requirement).then_some(id))
                        .ok_or_else(|| foreign("hosted primitive requirement was not published"))?;
                    CheckedBoundaryExecution::HostedPrimitive {
                        operation,
                        requirement,
                    }
                }
                Some(language_core::sealed_intrinsics::SealedIntrinsic::PlacementLifecycle {
                    operation,
                    content:
                        language_core::sealed_intrinsics::PlacementContent::Resident
                        | language_core::sealed_intrinsics::PlacementContent::Run,
                }) if reader.typed.access_borrow_factory(source.source).is_none() => {
                    match operation {
                        language_core::sealed_intrinsics::PlacementOperation::Initialize => {
                            CheckedBoundaryExecution::AccessInitialize
                        }
                        language_core::sealed_intrinsics::PlacementOperation::MoveOut => {
                            CheckedBoundaryExecution::AccessMoveOut
                        }
                        language_core::sealed_intrinsics::PlacementOperation::Relocate => {
                            CheckedBoundaryExecution::AccessRelocate
                        }
                        language_core::sealed_intrinsics::PlacementOperation::View => {
                            CheckedBoundaryExecution::AccessView
                        }
                    }
                }
                _ => CheckedBoundaryExecution::Provider,
                }
            } else if !source.source.is_valid() {
                CheckedBoundaryExecution::Provider
            } else {
                return Err(foreign("boundary lost its source owner"));
            };
            if has_result_reference_sources
                && !matches!(
                    execution,
                    CheckedBoundaryExecution::AccessView | CheckedBoundaryExecution::RunSlice(_)
                )
            {
                return Err(refusal(
                    "boundary reference results need retained public region declarations",
                ));
            }
            let result_lifetimes =
                if terminal_semantics::calls::owned_activation::transfers_owner(execution) {
                    // The checked case transfer preserves the original backing. A
                    // general provider cannot describe the hidden owner as a result leaf.
                    None
                } else if matches!(
                    execution,
                    terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                        language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                            | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                    )
                ) {
                    let access = if execution
                        == terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                            language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable,
                        ) {
                        terminal_psi::StructuralAccess::MutableBorrow
                    } else {
                        terminal_psi::StructuralAccess::SharedBorrow
                    };
                    Some(vec![terminal_psi::DeclaredResultLifetime {
                        inputs: vec![terminal_psi::BoundaryLifetimeDependency::Referent {
                            argument_index: 0,
                            access,
                        }],
                        results: vec![Vec::new()],
                    }])
                } else if let Some(reader) = declarations {
                    Some(
                        reader
                            .declared_result_lifetimes(
                                context,
                                &source.signature,
                                &module.types.structural_types,
                            )
                            .map_err(refusal)?
                            .ok_or_else(|| {
                                refusal(
                                    "boundary result has an unresolved declared lifetime frontier",
                                )
                            })?,
                    )
                } else {
                    Some(Vec::new())
                };
            let checked = if let Some(reader) = declarations {
                if execution.compiler_owned() {
                    let mut reach = Vec::new();
                    for service in &envelope.service_reach {
                        reach.push(
                            services
                                .identity(*service)
                                .ok_or_else(|| foreign("boundary reach has no exact identity"))?,
                        );
                    }
                    let mut entries = Vec::new();
                    for entry in &envelope.invocations {
                        if let terminal_psi::TerminalCallableInvocation::Service(service) = entry {
                            entries.push(services.identity(*service).ok_or_else(|| {
                                foreign("boundary invocation has no exact identity")
                            })?);
                        }
                    }
                    crate::declare::boundary(
                        reader.typed,
                        &reader.shared,
                        source.source,
                        &source.declaration,
                        execution,
                        &source.signature,
                        crate::declare::Published::new(
                            &mut reach,
                            &mut entries,
                            [envelope.suspends, envelope.blocks],
                        ),
                        &module.types.structural_types,
                        &mut qualifications.identities,
                    )
                    .map_err(|error| refusal(&error.message))?
                    .1
                } else {
                    let required = if reader
                        .typed
                        .trait_machine_signature(source.source)
                        .is_some()
                    {
                        source.source
                    } else {
                        let mut declarations =
                            reader.external_providers.rows.iter().filter(|row| {
                                row.source == source.source && row.boundary == Some(id)
                            });
                        let (Some(declared), None) = (declarations.next(), declarations.next())
                        else {
                            return Err(foreign(
                                "native boundary has no unique retained requirement association",
                            ));
                        };
                        self.row(declared.requirement)
                            .ok_or_else(|| foreign("native boundary lost its required source row"))?
                            .source
                    };
                    let owner = reader
                        .typed
                        .trait_definition_by_symbol(source.owner)
                        .filter(|trait_| trait_.is_boundary)
                        .or_else(|| {
                            reader
                                .typed
                                .trait_machine_signature(required)
                                .map(|(owner, _)| owner)
                        })
                        .ok_or_else(|| foreign("boundary lost its exact service declaration"))?;
                    let service_declaration = reader
                        .shared
                        .service_declaration_commitment(reader.typed, owner)
                        .map_err(|diagnostic| refusal(&diagnostic.message))?;
                    CheckedBoundaryCallable {
                        service_declaration,
                        source: declaration,
                        execution,
                        method_arguments: source
                            .declaration
                            .method_arguments(&mut qualifications.identities),
                    }
                }
            } else {
                let mut service_declaration = [0u8; 32];
                service_declaration[0..8].copy_from_slice(&id.get().to_le_bytes());
                service_declaration[8] = 1;
                CheckedBoundaryCallable {
                    service_declaration,
                    source: declaration,
                    execution,
                    method_arguments: source
                        .declaration
                        .method_arguments(&mut qualifications.identities),
                }
            };
            let reference_outputs = if execution
                == CheckedBoundaryExecution::OwnedActivation(
                    language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable,
                ) {
                Vec::new()
            } else if let Some(reader) = declarations {
                reader
                    .declared_reference_outputs(
                        context,
                        &source.signature,
                        &module.types.structural_types,
                        &header.structural_parameters,
                    )
                    .map_err(refusal)?
            } else {
                side_table_declared_reference_outputs(
                    &module.types.structural_types,
                    &header.structural_parameters,
                )
                .map_err(refusal)?
            };
            let installation_bound = declarations.is_some_and(|reader| {
                reader
                    .typed
                    .trait_machine_signature(source.source)
                    .is_some_and(|(owner, signature)| {
                        owner.is_boundary && signature.service_reach_is_installation_bound
                    })
            });
            let content_guarantees =
                terminal_psi::BoundaryContentGuarantee::from_contract(&header.proof)
                    .map_err(refusal)?;
            // A boundary declaration has no row for progress premises, so a
            // call could not cover them (termination.md, "Opaque progress
            // profiles").
            if !header.proof.termination_premises.is_empty() {
                return Err(refusal("boundary termination under a progress premise"));
            }
            module.interfaces.boundary_machines.push(BoundaryMachineDeclaration {
                id,
                identity: checked.source.callable,
                owner: checked.source.machine.clone(),
                declaration: Some(checked),
                numeric_intrinsic: if execution == CheckedBoundaryExecution::NumericPrimitive {
                    declarations.and_then(|reader| {
                        reader.typed.numeric_intrinsic_execution(source.source)
                    })
                } else {
                    None
                },
                role: BoundaryDeclarationRole::Callable,
                kind: source.kind,
                completion: source.completion,
                unconditional_termination: matches!(source.envelope.termination, TerminalCallableTermination::Terminates { ref premises } if premises.is_empty()),
                attachment: None,
                parameter_order: header.parameter_order,
                scalar_parameters: header.scalar_parameters.iter().map(|parameter| parameter.scalar_type).collect(),
                crash_routes: header.proof.crash_routes,
                structural_parameters: header.structural_parameters,
                result,
                result_reference_regions: Vec::new(),
                result_lifetimes,
                requires,
                normal_qualifications: Vec::new(),
                scalar_domain_requirements,
                membership_requires: header.proof.membership_requires,
                membership_ensures: header.proof.membership_ensures,
                scalar_requires: header.proof.requires,
                scalar_ensures: crate::canonical::clauses(
                    header
                        .proof
                        .ensures
                        .into_iter()
                        .map(|clause| clause.proposition)
                        .filter(|clause| {
                            !matches!(
                                clause,
                                semantic_vocabulary::Proposition::ContentConservation(_)
                            )
                        })
                        .collect(),
                    crate::canonical::Repeated::Merge,
                    context,
                )?,
                reference_outputs,
                program_local_root_introductions: Vec::new(),
                content_guarantees,
                service_reach_is_installation_bound: installation_bound,
                fixed_service_reach: if installation_bound { Vec::new() } else { envelope.service_reach.clone() },
                owning_service: source.owning_service,
                published_service_ceiling: envelope.service_reach,
                published_synchronous_entries: envelope.invocations.iter().filter_map(|entry| entry.service().copied()).collect(),
            });
        }
        module.identities = std::mem::take(&mut qualifications.identities).build();
        Ok(())
    }
}

fn side_table_declared_reference_outputs(
    types: &[terminal_psi::StructuralTypeDeclaration],
    parameters: &[terminal_psi::StructuralParameterDeclaration],
) -> Result<Vec<terminal_psi::BoundaryReferenceOutput>, &'static str> {
    use terminal_psi::{
        BoundaryLifetimeDependency, BoundaryReferenceDestination, BoundaryReferenceOutput,
        StructuralAccess, StructuralPathSegment,
    };
    use terminal_semantics::descriptor_lifetimes::descriptor_path;
    use terminal_semantics::descriptor_results::DescriptorSlotKind;

    let mut declared = Vec::new();
    for parameter in parameters {
        for kind in [DescriptorSlotKind::References, DescriptorSlotKind::Views] {
            let slots = kind
                .writable_slots(
                    types,
                    parameter.place,
                    parameter.structural_type,
                    parameter.access,
                )
                .ok_or("boundary parameter has an unresolved writable descriptor frontier")?;
            for slot in slots {
                let path = descriptor_path(types, parameter.structural_type, &slot.path)
                    .filter(|path| {
                        path.iter().all(|segment| {
                            matches!(
                                segment,
                                StructuralPathSegment::Field(_)
                                    | StructuralPathSegment::Case(_)
                                    | StructuralPathSegment::FixedIndex(_)
                            )
                        })
                    })
                    .ok_or("writable descriptor output has no exact storage path")?;
                let access = terminal_semantics::references::boundary_descriptor_access(
                    types, parameter, &path,
                )
                .ok_or("writable descriptor has no declared access")?;
                let dependency = if parameter.access == StructuralAccess::MutableBorrow {
                    BoundaryLifetimeDependency::Stored {
                        argument_index: parameter.position,
                        path: path.clone(),
                        access,
                    }
                } else {
                    BoundaryLifetimeDependency::Referent {
                        argument_index: parameter.position,
                        access: parameter.access,
                    }
                };
                declared.push(BoundaryReferenceOutput {
                    destination: BoundaryReferenceDestination::Parameter(parameter.position),
                    path,
                    access,
                    dependencies: vec![dependency],
                });
            }
        }
    }
    if declared.len() > 1 {
        declared.sort_unstable();
    }
    Ok(declared)
}

#[cfg(test)]
mod side_table_boundary_output_tests {
    use super::side_table_declared_reference_outputs;
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use terminal_psi::{
        BoundaryLifetimeDependency, BoundaryReferenceDestination, ByteSequenceCarrier,
        StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    #[test]
    fn mutable_byte_slice_boundary_parameter_gets_covering_reference_output() {
        let slice_type_id = StructuralTypeId::new(1).expect("type id 1");
        let types = vec![StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            id: slice_type_id,
            identity: TerminalIdentityIndex::ABSENT,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
            scalar_restriction: None,
            requires: Vec::new(),
        }];
        let parameters = vec![StructuralParameterDeclaration {
            position: 0,
            place: PlaceId::new(1).expect("place 1"),
            structural_type: slice_type_id,
            access: StructuralAccess::MutableBorrow,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        }];

        let outputs = side_table_declared_reference_outputs(&types, &parameters)
            .expect("mutable slice boundary parameter must produce a reference output");
        assert_eq!(outputs.len(), 1);
        assert_eq!(
            outputs[0].destination,
            BoundaryReferenceDestination::Parameter(0)
        );
        assert!(outputs[0].path.is_empty());
        assert_eq!(outputs[0].access, StructuralAccess::MutableBorrow);
        assert_eq!(
            outputs[0].dependencies,
            vec![BoundaryLifetimeDependency::Stored {
                argument_index: 0,
                path: Vec::new(),
                access: StructuralAccess::MutableBorrow,
            }]
        );
    }
}
