// Support file for `declare`: stores bodyless boundary machine declarations and publishes them into `TerminalModule` with resolved lifetimes, reference outputs, and service ceilings.

use arena::IdTable;
use semantic_vocabulary::{BoundaryCompletion, BoundaryMachineId, MachineId};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::{
    BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
    BoundaryStructuralResultDeclaration, CheckedBoundaryCallable, CheckedBoundaryExecution,
    StructuralDomainRequirement, TerminalCallableTermination, TerminalMachineResult,
};

use crate::{Outcome, Signature};

#[derive(Clone, Copy)]
pub struct BoundaryPublishInputs<'a> {
    pub signatures: &'a IdTable<MachineId, Signature>,
    pub outcomes: &'a IdTable<MachineId, Outcome>,
    pub records: &'a crate::lower::places::Records<'a>,
    pub callables: &'a crate::callables::CallableNamespace,
    pub structural_type_index:
        Option<&'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct GeneratedAccessorBoundary {
    pub identity: std::sync::Arc<str>, // Interned callable identity for the generated accessor boundary.
    pub owner_identity: std::sync::Arc<str>, // Interned nominal identity of the owning data type.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct BoundaryResultLifetimeInput {
    pub position: usize,
    pub referent: bool,
    pub stored: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct BoundarySource {
    pub source: SymbolHandle, // Invalid handle marks an anonymous provider-backed boundary; valid handle requires `execution`.
    pub kind: semantic_vocabulary::BoundaryRequirementKind, // Distinguishes standalone boundary machines from trait requirement slots.
    pub signature: Signature, // Authored parameter/result types, contracts, and effect ceilings.
    pub envelope: crate::publication::reach::SourceEnvelope, // Operational envelope (suspension, blocking, termination) before service resolution.
    pub completion: BoundaryCompletion, // Normal return vs. external completion (e.g., process exit).
    pub owning_service: Option<semantic_vocabulary::ServiceId>, // Present only when this boundary is a method on a declared service trait.
    pub service_reach_is_installation_bound: bool, // True when authored `reaches <= ...` defers concrete reach to the selected provider.
    pub declaration: crate::declare::BoundaryDeclarationSource, // Source-level nominal and callable metadata for provider declaration emission.
    pub accessor: Option<GeneratedAccessorBoundary>, // When `Some`, publishes a lightweight compiler-generated accessor without provider metadata.
    /// Source formal positions whose declared types carry a lifetime the
    /// result type names (lifetimes.md, "Returned views"). `None` when the
    /// declaration names no result lifetime; `Some(empty)` when the result's
    /// lifetimes are caller-chosen.
    pub result_lifetime_inputs: Option<Vec<BoundaryResultLifetimeInput>>,
    /// A returned type parameter instantiated as a reference comes from
    /// the elements of the array, independently of the array borrow.
    pub returns_stored_element: bool,
    /// Compiler-owned execution identity for sealed Core boundary intrinsics.
    pub execution: Option<CheckedBoundaryExecution>,
}
#[derive(Debug, Clone, Default)]
pub(crate) struct BoundaryNamespace {
    pub rows: IdTable<BoundaryMachineId, BoundarySource>, // Indexed 1:1 by `BoundaryMachineId`; published in table order into `TerminalModule`.
}
impl BoundaryNamespace {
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

    pub fn publish_into(
        &self,
        context: MachineId,
        inputs: BoundaryPublishInputs<'_>,
        structural_types: &[terminal_psi::StructuralTypeDeclaration],
        identities: &mut terminal_psi::TerminalIdentityTable,
        interfaces: &mut terminal_psi::ProgramInterfaces,
        qualifications: &mut crate::qualifications::Qualifications,
        prelude_ledger: Option<&crate::elaboration::prelude_storage::FinishedPreludeStorageLedger>,
    ) -> Checked<()> {
        let BoundaryPublishInputs {
            signatures,
            outcomes,
            records,
            callables,
            structural_type_index,
        } = inputs;
        let foreign = |detail: &str| crate::publication::identity(context, detail);
        let refusal = |detail: &str| Refusal {
            site: terminal_check_tables::RefusalSite::Machine(context, Construct::Machine),
            reason: RefusalReason::Unsupported,
            source_span: None,
            detail: Box::from(detail),
            obligation: None,
        };
        if !interfaces.boundary_machines.is_empty() {
            return Err(foreign("boundary declarations were already published"));
        }
        if self.rows.is_empty() {
            return Ok(());
        }
        let eligible_for_frozen = prelude_ledger.is_some()
            && callables.contracts.is_empty()
            && callables.descriptors.is_empty()
            && callables.envelopes.is_empty()
            && callables.stored_result_sources.is_empty()
            && self.rows.iter().all(|(_, row)| {
                !matches!(row.signature.crashes, crate::body::CrashCeiling::Inferred)
                    && !matches!(row.signature.reaches, crate::Ceiling::Inferred)
                    && !matches!(row.signature.invokes, crate::Ceiling::Inferred)
                    && row.signature.membership_requires.is_empty()
                    && row.signature.membership_ensures.is_empty()
                    && row.signature.content_ensures.is_empty()
            });
        let pre_identities_snapshot = if eligible_for_frozen {
            if let Some(ledger) = prelude_ledger
                && let Some((added_identities, declarations)) = ledger.lookup_published_boundaries(
                    &self.rows,
                    structural_types,
                    &qualifications.domain_sources,
                    &interfaces.services,
                    identities,
                )
            {
                let mut builder = std::mem::take(identities).into_builder();
                for text in added_identities.iter() {
                    let _ = builder.intern(text);
                }
                *identities = builder.build();
                interfaces.boundary_machines = declarations.to_vec();
                return Ok(());
            }
            Some(identities.clone())
        } else {
            None
        };
        let owned_type_index;
        let hoisted_type_index = match structural_type_index {
            Some(index) => index,
            None => {
                owned_type_index =
                    terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                        structural_types,
                    );
                &owned_type_index
            }
        };
        let commitment_types =
            super::commitment_types::CommitmentTypes::new(structural_types).map_err(foreign)?;
        qualifications.identities = std::mem::take(identities).into_builder();
        for (id, source) in self.rows.iter() {
            let envelope = source.envelope.lower(context)?;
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
                        qualifications: (result.qualifications).to_vec(),
                        projected_qualifications: (result.projected_qualifications).to_vec(),
                    })
                }
            };
            if let Some(accessor) = &source.accessor {
                let identity = qualifications.identities.intern(&accessor.identity);
                let owner = terminal_psi::NominalDeclarationIdentity::new(
                    qualifications.identities.intern(&accessor.owner_identity),
                );
                interfaces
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
                        scalar_secret_parameters: header
                            .scalar_parameters
                            .iter()
                            .enumerate()
                            .filter_map(|(index, parameter)| {
                                parameter.secrecy.is_secret().then_some(index as u32)
                            })
                            .collect(),
                        crash_routes: Vec::new(),
                        structural_parameters: header.structural_parameters,
                        result,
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
                &qualifications.domain_sources,
                &source.declaration,
                &source.signature,
                &header.proof,
                &envelope,
                &commitment_types,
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
            let execution = if let Some(execution) = source.execution {
                execution
            } else if !source.source.is_valid() {
                CheckedBoundaryExecution::Provider
            } else {
                return Err(foreign("boundary lost its source owner"));
            };
            if has_result_reference_sources
                && !matches!(
                    execution,
                    CheckedBoundaryExecution::AccessView
                        | CheckedBoundaryExecution::CoreResident(
                            language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowPinnedMut
                                | language_core::sealed_intrinsics::CoreResidentOperation::PinnedAsRef
                                | language_core::sealed_intrinsics::CoreResidentOperation::StackBackingOpen
                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSlice
                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSliceMut
                        )
                        | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                        | CheckedBoundaryExecution::CoreEach(
                            language_core::sealed_intrinsics::CoreEachOperation::BorrowOne
                                | language_core::sealed_intrinsics::CoreEachOperation::BorrowOneMut
                                | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOne
                                | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOneMut
                        )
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
                } else if let CheckedBoundaryExecution::CoreEach(each_op) = execution
                    && each_op.is_merge()
                    && let BoundaryMachineResult::Structural(output) = &result
                {
                    // `Each::merge` / `EachQuantity::merge_quantity` / `SparseEach::sparse_merge`
                    // conservatively retain the union of all lenders carried by both inputs.
                    let leaves = |root, multiplicity| {
                        terminal_semantics::borrowed_result_leaves(
                            hoisted_type_index,
                            root,
                            multiplicity,
                            4096,
                        )
                        .map_err(refusal)
                    };
                    let results = leaves(output.structural_type, output.multiplicity)?
                        .into_iter()
                        .map(|leaf| leaf.path)
                        .collect::<Vec<_>>();
                    let mut inputs = Vec::new();
                    for parameter in &header.structural_parameters {
                        for leaf in leaves(parameter.structural_type, parameter.multiplicity)? {
                            inputs.push(terminal_psi::BoundaryLifetimeDependency::Stored {
                                argument_index: parameter.position,
                                path: leaf.path,
                                access: leaf.access,
                            });
                        }
                    }
                    inputs.sort_unstable();
                    inputs.dedup();
                    Some(if results.is_empty() {
                        Vec::new()
                    } else {
                        vec![terminal_psi::DeclaredResultLifetime { inputs, results }]
                    })
                } else if let Some(sources) = &source.result_lifetime_inputs
                    && let BoundaryMachineResult::Structural(output) = &result
                {
                    // The written lifetime relation ties each borrowed result
                    // leaf to the inputs carrying that lifetime, so the caller
                    // keeps their loans live while the result is used.
                    let leaves = |root, multiplicity| {
                        terminal_semantics::borrowed_result_leaves(
                            hoisted_type_index,
                            root,
                            multiplicity,
                            4096,
                        )
                        .map_err(refusal)
                    };
                    let results = leaves(output.structural_type, output.multiplicity)?
                        .into_iter()
                        .map(|leaf| leaf.path)
                        .collect::<Vec<_>>();
                    let mut inputs = Vec::new();
                    for &input in sources {
                        let position = input.position;
                        if !source.signature.is_place(position) {
                            return Err(refusal(
                                "boundary result lifetime names a formal without storage",
                            ));
                        }
                        // `result_lifetime_inputs` stores source formal positions across all
                        // parameters, so count preceding place formals to index `structural_parameters`.
                        let lane = (0..position)
                            .filter(|&earlier| source.signature.is_place(earlier))
                            .count();
                        let parameter =
                            header.structural_parameters.get(lane).ok_or_else(|| {
                                refusal("boundary result lifetime formal has no structural lane")
                            })?;
                        if !source.returns_stored_element
                            && input.referent
                            && source.signature.borrowed(position).is_some()
                        {
                            inputs.push(terminal_psi::BoundaryLifetimeDependency::Referent {
                                argument_index: parameter.position,
                                access: parameter.access,
                            });
                        }
                        if source.returns_stored_element || input.stored {
                            for leaf in leaves(parameter.structural_type, parameter.multiplicity)? {
                                inputs.push(terminal_psi::BoundaryLifetimeDependency::Stored {
                                    argument_index: parameter.position,
                                    path: leaf.path,
                                    access: leaf.access,
                                });
                            }
                        }
                    }
                    if source.returns_stored_element && !results.is_empty() && inputs.is_empty() {
                        return Err(refusal("returned array element has no stored input loan"));
                    }
                    inputs.sort_unstable();
                    inputs.dedup();
                    Some(if results.is_empty() {
                        Vec::new()
                    } else {
                        vec![terminal_psi::DeclaredResultLifetime { inputs, results }]
                    })
                } else if let BoundaryMachineResult::Structural(output) = &result {
                    // An elided result lifetime takes its relation from one
                    // unambiguous reference input, or is caller-chosen when no
                    // input carries a borrow (lifetimes.md, "Returned views").
                    Some(
                        elided_boundary_result_lifetimes(
                            hoisted_type_index,
                            header.structural_parameters.as_slice(),
                            output,
                        )
                        .map_err(refusal)?,
                    )
                } else {
                    Some(Vec::new())
                };
            // A standalone boundary owns its checked callable contract. Its
            // module-local slot carries no declaration identity.
            let checked = CheckedBoundaryCallable {
                service_declaration: declaration.contract,
                source: declaration,
                execution,
                method_arguments: Vec::new(),
                operational_dependencies: None,
            };
            let reference_outputs = if matches!(
                execution,
                CheckedBoundaryExecution::OwnedActivation(
                    language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable,
                ) | CheckedBoundaryExecution::CoreResident(_)
                    | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                    | CheckedBoundaryExecution::CoreEach(_)
                    | CheckedBoundaryExecution::AccessView
            ) {
                Vec::new()
            } else {
                side_table_declared_reference_outputs(
                    structural_types,
                    &header.structural_parameters,
                )
                .map_err(refusal)?
            };
            let installation_bound = source.service_reach_is_installation_bound;
            let content_guarantees =
                terminal_psi::BoundaryContentGuarantee::from_contract(&header.proof)
                    .map_err(refusal)?;
            // A boundary declaration has no row for progress premises, so a
            // call could not cover them (termination.md, "Opaque progress
            // profiles").
            if !header.proof.termination_premises.is_empty() {
                return Err(refusal("boundary termination under a progress premise"));
            }
            interfaces.boundary_machines.push(BoundaryMachineDeclaration {
                id,
                identity: checked.source.callable,
                owner: checked.source.machine.clone(),
                declaration: Some(checked),
                numeric_intrinsic: None,
                role: BoundaryDeclarationRole::Callable,
                kind: source.kind,
                completion: source.completion,
                unconditional_termination: matches!(source.envelope.termination, TerminalCallableTermination::Terminates { ref premises } if premises.is_empty()),
                attachment: None,
                parameter_order: header.parameter_order,
                scalar_parameters: header.scalar_parameters.iter().map(|parameter| parameter.scalar_type).collect(),
                scalar_secret_parameters: header
                    .scalar_parameters
                    .iter()
                    .enumerate()
                    .filter_map(|(index, parameter)| {
                        parameter.secrecy.is_secret().then_some(index as u32)
                    })
                    .collect(),
                crash_routes: header.proof.crash_routes,
                structural_parameters: header.structural_parameters,
                result,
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
        *identities = std::mem::take(&mut qualifications.identities).build();
        if let (Some(ledger), Some(pre_identities)) = (prelude_ledger, pre_identities_snapshot) {
            let mut added_identities = Vec::new();
            let mut identity_index = 1u32;
            while pre_identities
                .text(terminal_psi::TerminalIdentityIndex(identity_index))
                .is_some()
            {
                identity_index += 1;
            }
            while let Some(text) =
                identities.text(terminal_psi::TerminalIdentityIndex(identity_index))
            {
                added_identities.push(std::sync::Arc::from(text));
                identity_index += 1;
            }
            ledger.record_published_boundaries(
                crate::elaboration::prelude_storage::PublishedBoundaryContext {
                    rows: &self.rows,
                    structural_types,
                    domain_sources: &qualifications.domain_sources,
                    services: &interfaces.services,
                },
                pre_identities,
                added_identities,
                &interfaces.boundary_machines,
            );
        }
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
                // A mutable-borrow parameter can be overwritten in place, so its output
                // depends on the stored descriptor slot; other accesses depend on the referent.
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

fn elided_boundary_result_lifetimes(
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    parameters: &[terminal_psi::StructuralParameterDeclaration],
    output: &BoundaryStructuralResultDeclaration,
) -> Result<Vec<terminal_psi::DeclaredResultLifetime>, &'static str> {
    let results = terminal_semantics::borrowed_result_leaves(
        type_index,
        output.structural_type,
        output.multiplicity,
        4096,
    )?
    .into_iter()
    .map(|leaf| leaf.path)
    .collect::<Vec<_>>();
    if results.is_empty() {
        return Ok(Vec::new());
    }
    let mut candidates = Vec::new();
    for parameter in parameters {
        if parameter.access != terminal_psi::StructuralAccess::Owned {
            candidates.push(terminal_psi::BoundaryLifetimeDependency::Referent {
                argument_index: parameter.position,
                access: parameter.access,
            });
        }
        if parameter.access != terminal_psi::StructuralAccess::WriteOnlyBorrow {
            let direct_view_access =
                type_index
                    .find(parameter.structural_type)
                    .and_then(|decl| match decl.shape {
                        terminal_psi::StructuralTypeShape::ElementView { access, .. }
                        | terminal_psi::StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { access }
                            | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. },
                        ) => access,
                        _ => None,
                    });
            if let Some(view_access) = direct_view_access {
                if parameter.access == terminal_psi::StructuralAccess::Owned {
                    candidates.push(terminal_psi::BoundaryLifetimeDependency::Stored {
                        argument_index: parameter.position,
                        path: Vec::new(),
                        access: view_access,
                    });
                }
            } else {
                let leaves = terminal_semantics::borrowed_result_leaves(
                    type_index,
                    parameter.structural_type,
                    parameter.multiplicity,
                    4096,
                )?;
                for leaf in leaves {
                    // Non-owned parameters already contributed a `Referent` candidate above;
                    // skip the root leaf so we do not duplicate it as a `Stored` candidate.
                    if parameter.access != terminal_psi::StructuralAccess::Owned
                        && leaf.path.is_empty()
                    {
                        continue;
                    }
                    candidates.push(terminal_psi::BoundaryLifetimeDependency::Stored {
                        argument_index: parameter.position,
                        path: leaf.path,
                        access: leaf.access,
                    });
                }
            }
        }
    }
    candidates.sort_unstable();
    candidates.dedup();
    match candidates.len() {
        0 | 1 => Ok(vec![terminal_psi::DeclaredResultLifetime {
            inputs: candidates,
            results,
        }]),
        _ => {
            Err("ambiguous elided boundary result lifetime; write the lifetime relation explicitly")
        }
    }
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
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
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

    #[test]
    fn elided_boundary_result_lifetime_binds_single_borrowed_input_including_linear_view() {
        let claim_type_id = StructuralTypeId::new(1).expect("type id 1");
        let slice_type_id = StructuralTypeId::new(2).expect("type id 2");
        let types = vec![
            StructuralTypeDeclaration {
                declaration_identity: TerminalIdentityIndex::ABSENT,
                quotient_carrier: None,
                id: claim_type_id,
                identity: TerminalIdentityIndex::ABSENT,
                owns_linear_claim: true,
                multiplicity: StructuralMultiplicity::Linear,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: TerminalIdentityIndex::ABSENT,
                quotient_carrier: None,
                id: slice_type_id,
                identity: TerminalIdentityIndex::ABSENT,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }),
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];
        let parameters = vec![StructuralParameterDeclaration {
            position: 0,
            place: PlaceId::new(1).expect("place 1"),
            structural_type: claim_type_id,
            access: StructuralAccess::MutableBorrow,
            multiplicity: StructuralMultiplicity::Linear,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }];
        let output = terminal_psi::BoundaryStructuralResultDeclaration {
            structural_type: slice_type_id,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        };

        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        let lifetimes = super::elided_boundary_result_lifetimes(&type_index, &parameters, &output)
            .expect("single borrowed linear-view input must bind elided result lifetime");
        assert_eq!(
            lifetimes,
            vec![terminal_psi::DeclaredResultLifetime {
                inputs: vec![BoundaryLifetimeDependency::Referent {
                    argument_index: 0,
                    access: StructuralAccess::MutableBorrow,
                }],
                results: vec![Vec::new()],
            }]
        );
    }

    #[test]
    fn elided_boundary_result_lifetime_refuses_ambiguous_borrowed_inputs() {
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
                access: Some(StructuralAccess::SharedBorrow),
            }),
            scalar_restriction: None,
            requires: Vec::new(),
        }];
        let parameters = vec![
            StructuralParameterDeclaration {
                position: 0,
                place: PlaceId::new(1).expect("place 1"),
                structural_type: slice_type_id,
                access: StructuralAccess::SharedBorrow,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            },
            StructuralParameterDeclaration {
                position: 1,
                place: PlaceId::new(2).expect("place 2"),
                structural_type: slice_type_id,
                access: StructuralAccess::SharedBorrow,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            },
        ];
        let output = terminal_psi::BoundaryStructuralResultDeclaration {
            structural_type: slice_type_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        };

        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        let error = super::elided_boundary_result_lifetimes(&type_index, &parameters, &output)
            .expect_err("two borrowed inputs must reject ambiguous elided result lifetime");
        assert!(
            error.contains("ambiguous elided boundary result lifetime"),
            "unexpected refusal: {error}"
        );
    }
}
