#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

//! Lowers external `AdmittedChi` machines, imported host machines, expressions,
//! statements, and checked SIMD operations into `chi_internal::body` and drives
//! the shared `elaboration::lower_side_table_program` + `finish_side_table_storage`
//! pipeline.

use std::sync::Arc;

use arena::IdTable;
use chi::{
    AdmittedChi, ChiBinaryOp, ChiBorrowMode, ChiCallTarget, ChiCrashCause, ChiExprId, ChiExprKind,
    ChiMachine, ChiModuleView, ChiOrigin, ChiOverflowPolicy, ChiPattern, ChiRanking, ChiScalarType,
    ChiSecrecy, ChiSimdOp, ChiStmtId, ChiStmtKind, ChiUnaryOp,
};
use chi_admission::ReceivingEnvironment;
use language_core::ReferenceAccess;
use language_core::inline_assembly::AsmTargetApplicability;
use language_core::sealed_intrinsics::CollectionPrimitive;
use semantic_vocabulary::{
    BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, CrashCause, IeeeFloatValue,
    IntegerSign, IntegerType, IntegerValue, MachineId, PackedFloatBinaryOperation,
    PackedFloatTernaryOperation, PackedIntegerBinaryOperation, PlaceId, Proposition, ScalarTerm,
    ScalarType, ServiceId, ValueId,
};
use terminal_check_tables::names::MachineNames;
use terminal_psi::{
    CrashRouteBucket, CrashRouteGuard, ServiceDeclaration, TerminalCallableTermination,
};

use super::contracts::{
    ClauseScope, FormalContractInfo, integer_value_for_chi, lower_proposition, lower_ranking,
};
use super::origins::ChiOriginTable;
use super::types::{
    ExternalTypeContext, ExternalTypeId, LoweredTypeKind, lower_overflow_policy, lower_scalar_type,
    scalar_home_identity, u64_integer_type, u64_scalar_type,
};
use super::{ExternalChiLowerError, LoweredExternalChi};
use crate::SourceOrigin;
use crate::body::{
    ArmGuard, Body, Borrowed, BorrowedReferent, CallTarget, CaseSelector, Ceiling,
    CollectionContract, CompletedValueCapture, CrashCeiling, Expression, ExpressionKind,
    MatchOperand, OperationalCeilings, PackedIntegerOperation, Policy, Qualification, Regions,
    Selector, Signature, Statement, Strict, Target, Termination, ValueType,
};
use crate::declare::boundaries::{BoundaryNamespace, BoundarySource};
use crate::declare::boundary_sources::BoundaryDeclarationSource;
use crate::handoff::PlannedDeclaration;
use chi_internal::publication::reach::SourceEnvelope;

/// Interns declared service reach names into dense `ServiceId`s.
pub(super) struct ServiceTable {
    pub(super) entries: Vec<(Box<str>, ServiceId)>,
    next_service_id: u64,
}

impl ServiceTable {
    pub(super) fn new() -> Self {
        Self {
            entries: Vec::new(),
            next_service_id: 1,
        }
    }

    pub(super) fn from_bindings(bindings: &[(Box<str>, ServiceId)]) -> Self {
        let max_id = bindings.iter().map(|(_, id)| id.get()).max().unwrap_or(0);
        Self {
            entries: bindings.to_vec(),
            next_service_id: max_id.saturating_add(1).max(1),
        }
    }

    pub(super) fn intern(&mut self, name: &str) -> Result<ServiceId, String> {
        if let Some((_, existing)) = self
            .entries
            .iter()
            .find(|(entry, _)| entry.as_ref() == name)
        {
            return Ok(*existing);
        }
        let id = ServiceId::new(self.next_service_id)
            .ok_or_else(|| "service identity overflow".to_owned())?;
        self.next_service_id = self
            .next_service_id
            .checked_add(1)
            .ok_or_else(|| "service identity overflow".to_owned())?;
        self.entries.push((Box::from(name), id));
        Ok(id)
    }
}

/// Cached signature metadata for a local machine or imported host machine.
#[derive(Debug, Clone)]
pub(super) struct CallableMeta {
    pub(super) param_types: Box<[ExternalTypeId]>,
    pub(super) param_borrows: Box<[Option<ReferenceAccess>]>,
    pub(super) result_type: ExternalTypeId,
    pub(super) reaches: Box<[ServiceId]>,
}

/// Per-local-variable binding in the current lexical scope.
#[derive(Debug, Clone, Copy)]
pub(super) struct ScopedLocalBinding {
    body_slot: usize,
    value_type: ExternalTypeId,
}

/// Lowers one `AdmittedChi` module through the shared `chi-to-lowered-program` pipeline.
pub(crate) fn lower_module(
    admitted: &AdmittedChi,
    environment: &ReceivingEnvironment,
) -> Result<LoweredExternalChi, ExternalChiLowerError> {
    if admitted.environment_fingerprint() != environment.fingerprint() {
        return Err(ExternalChiLowerError::new(
            "AdmittedChi environment fingerprint does not match the receiving environment",
            None,
        ));
    }
    let view = admitted.view();
    if view.machines.is_empty() {
        return Err(ExternalChiLowerError::new(
            "AdmittedChi contains no machines to lower",
            None,
        ));
    }
    let entry_index = view.entry_machine.unwrap_or(0) as usize;
    if entry_index >= view.machines.len() {
        return Err(ExternalChiLowerError::new(
            format!("AdmittedChi entry machine index {entry_index} is out of range"),
            None,
        ));
    }

    let mut origins = ChiOriginTable::new();
    let mut types = ExternalTypeContext::new(view, environment)
        .map_err(|msg| ExternalChiLowerError::new(msg, None))?;
    let mut services = ServiceTable::new();
    let resolved_nominals = &admitted.resolved_imports().resolved_nominals;
    let resolved_machines = &admitted.resolved_imports().resolved_machines;

    // 1. Lower imported host machines into `BoundaryNamespace`.
    let mut boundaries = BoundaryNamespace::default();
    let mut imported_boundary_ids: Vec<BoundaryMachineId> =
        Vec::with_capacity(view.imported_machines.len());
    let mut imported_meta: Vec<CallableMeta> = Vec::with_capacity(view.imported_machines.len());
    for (import_index, imported) in view.imported_machines.iter().enumerate() {
        let origin_entry_source = origins.intern(imported.origin, view);
        let host_id = *resolved_machines.get(import_index).ok_or_else(|| {
            ExternalChiLowerError::with_span(
                format!("missing resolved host machine for import {import_index}"),
                origin_entry_source.span(),
                &origins,
            )
        })?;
        let host = *environment.machine(host_id).ok_or_else(|| {
            ExternalChiLowerError::with_span(
                format!(
                    "host machine {} not found in ReceivingEnvironment",
                    host_id.0
                ),
                origin_entry_source.span(),
                &origins,
            )
        })?;
        let host_params = environment.machine_parameters(&host).ok_or_else(|| {
            ExternalChiLowerError::with_span(
                "malformed host machine parameter slice in ReceivingEnvironment",
                origin_entry_source.span(),
                &origins,
            )
        })?;
        let mut sig_params = Vec::with_capacity(host_params.len());
        let mut sig_borrowed = Vec::new();
        let mut meta_param_types = Vec::with_capacity(host_params.len());
        let mut meta_param_borrows = Vec::with_capacity(host_params.len());
        for (position, host_param) in host_params.iter().enumerate() {
            let ext_ty = types
                .lower_host_type(host_param.param_type, environment)
                .map_err(|msg| {
                    ExternalChiLowerError::with_span(msg, origin_entry_source.span(), &origins)
                })?;
            let (carrier_vt, borrow_opt) =
                lower_parameter_carrier(position, ext_ty, host_param.borrow_mode, &mut types)
                    .map_err(|msg| {
                        ExternalChiLowerError::with_span(msg, origin_entry_source.span(), &origins)
                    })?;
            sig_params.push(carrier_vt);
            meta_param_types.push(ext_ty);
            if let Some(borrowed) = borrow_opt {
                meta_param_borrows.push(Some(borrowed.access));
                sig_borrowed.push(borrowed);
            } else {
                meta_param_borrows.push(None);
            }
        }
        let ret_ext = types
            .lower_host_type(host.return_type, environment)
            .map_err(|msg| {
                ExternalChiLowerError::with_span(msg, origin_entry_source.span(), &origins)
            })?;
        let host_reaches = environment.machine_reaches(&host).ok_or_else(|| {
            ExternalChiLowerError::with_span(
                "malformed host machine reaches slice in ReceivingEnvironment",
                origin_entry_source.span(),
                &origins,
            )
        })?;
        let mut reach_ids = Vec::with_capacity(host_reaches.len());
        for &reach_str_id in host_reaches {
            let reach_name = environment.str_text(reach_str_id).unwrap_or("");
            if !reach_name.is_empty() {
                let svc_id = services.intern(reach_name).map_err(|msg| {
                    ExternalChiLowerError::with_span(msg, origin_entry_source.span(), &origins)
                })?;
                if !reach_ids.contains(&svc_id) {
                    reach_ids.push(svc_id);
                }
            }
        }
        reach_ids.sort_unstable();
        let host_crashes = environment.machine_crashes(&host).ok_or_else(|| {
            ExternalChiLowerError::with_span(
                "malformed host machine crashes slice in ReceivingEnvironment",
                origin_entry_source.span(),
                &origins,
            )
        })?;
        let crashes = lower_crash_ceiling(host_crashes);
        let signature = Signature {
            operational: OperationalCeilings {
                suspension: Some(false),
                blocking: Some(false),
                must_suspend: false,
                must_block: false,
                must_crash: false,
            },
            parameters: Arc::from(sig_params),
            erased: Arc::from([]),
            borrowed: Arc::from(sig_borrowed),
            result: types.value_type(ret_ext),
            membership_requires: Arc::from([]),
            membership_ensures: Arc::from([]),
            termination_premises: Arc::from([]),
            content_ensures: Arc::from([]),
            requires: Arc::from([]),
            ensures: Arc::from([]),
            crashes,
            reaches: Ceiling::Authored(reach_ids.clone()),
            invokes: Ceiling::Authored(Vec::new()),
            termination: Termination::Promised,
            ranking: None,
        };
        let pkg = environment.str_text(host.package_name).unwrap_or("");
        let mod_path = environment.str_text(host.module_path).unwrap_or("");
        let decl_name = environment
            .str_text(host.declaration_name)
            .unwrap_or("host");
        let full_name = if mod_path.is_empty() {
            format!("{pkg}::{decl_name}")
        } else {
            format!("{pkg}::{mod_path}::{decl_name}")
        };
        let declaration =
            BoundaryDeclarationSource::for_side_table_boundary(&full_name, &signature);
        let boundary_id = boundaries.rows.push(BoundarySource {
            source: symbols::SymbolHandle::invalid(),
            kind: if host.is_requirement_slot {
                BoundaryRequirementKind::Trait
            } else {
                BoundaryRequirementKind::Machine
            },
            signature,
            envelope: SourceEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
            completion: BoundaryCompletion::NormalReturn,
            owning_service: None,
            service_reach_is_installation_bound: false,
            declaration,
            accessor: None,
            result_lifetime_inputs: None,
            returns_stored_element: false,
            execution: None,
        });
        imported_boundary_ids.push(boundary_id);
        imported_meta.push(CallableMeta {
            param_types: meta_param_types.into_boxed_slice(),
            param_borrows: meta_param_borrows.into_boxed_slice(),
            result_type: ret_ext,
            reaches: reach_ids.into_boxed_slice(),
        });
    }

    // 2. Lower all local machine signatures (pass 1) so recursive and mutual calls
    //    have complete callee metadata before lowering bodies.
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    let mut local_machine_ids: Vec<MachineId> = Vec::with_capacity(view.machines.len());
    let mut local_meta: Vec<CallableMeta> = Vec::with_capacity(view.machines.len());
    let mut local_formal_info: Vec<FormalContractInfo> = Vec::with_capacity(view.machines.len());
    let mut machine_names_list: Vec<(Box<str>, MachineId)> =
        Vec::with_capacity(view.machines.len());
    let mut public_machines_list: Vec<MachineId> = Vec::with_capacity(view.machines.len());

    for (machine_index, machine) in view.machines.iter().enumerate() {
        let machine_origin = origins.intern(machine.origin, view);
        let params = machine
            .parameters
            .checked_slice(view.parameters)
            .ok_or_else(|| {
                ExternalChiLowerError::with_span(
                    format!("machine {machine_index} has invalid parameter range"),
                    machine_origin.span(),
                    &origins,
                )
            })?;
        let mut sig_params = Vec::with_capacity(params.len());
        let mut sig_borrowed = Vec::new();
        let mut meta_param_types = Vec::with_capacity(params.len());
        let mut meta_param_borrows = Vec::with_capacity(params.len());
        for (position, param) in params.iter().enumerate() {
            let ext_ty = types
                .lower_chi_type(param.param_type, view, resolved_nominals, environment)
                .map_err(|msg| {
                    ExternalChiLowerError::with_span(msg, machine_origin.span(), &origins)
                })?;
            let (carrier_vt, borrow_opt) =
                lower_parameter_carrier(position, ext_ty, param.borrow_mode, &mut types).map_err(
                    |msg| ExternalChiLowerError::with_span(msg, machine_origin.span(), &origins),
                )?;
            sig_params.push(carrier_vt);
            meta_param_types.push(ext_ty);
            if let Some(borrowed) = borrow_opt {
                meta_param_borrows.push(Some(borrowed.access));
                sig_borrowed.push(borrowed);
            } else {
                meta_param_borrows.push(None);
            }
        }
        let ret_ext = types
            .lower_chi_type(machine.return_type, view, resolved_nominals, environment)
            .map_err(|msg| {
                ExternalChiLowerError::with_span(msg, machine_origin.span(), &origins)
            })?;

        let raw_reaches = machine
            .reaches
            .checked_slice(view.reach_names)
            .ok_or_else(|| {
                ExternalChiLowerError::with_span(
                    format!("machine {machine_index} has invalid reaches range"),
                    machine_origin.span(),
                    &origins,
                )
            })?;
        let mut reach_ids = Vec::with_capacity(raw_reaches.len());
        for &reach_str_id in raw_reaches {
            let reach_name = view.str_text(reach_str_id).unwrap_or("");
            if !reach_name.is_empty() {
                let svc_id = services.intern(reach_name).map_err(|msg| {
                    ExternalChiLowerError::with_span(msg, machine_origin.span(), &origins)
                })?;
                if !reach_ids.contains(&svc_id) {
                    reach_ids.push(svc_id);
                }
            }
        }
        reach_ids.sort_unstable();

        let raw_crashes = machine
            .crashes
            .checked_slice(view.crash_causes)
            .ok_or_else(|| {
                ExternalChiLowerError::with_span(
                    format!("machine {machine_index} has invalid crashes range"),
                    machine_origin.span(),
                    &origins,
                )
            })?;
        let crashes = lower_crash_ceiling(raw_crashes);
        let termination = match machine.ranking {
            ChiRanking::None => Termination::Silent,
            ChiRanking::Term(_) | ChiRanking::Lexicographic(_) => Termination::Promised,
        };

        let mut signature = Signature {
            operational: OperationalCeilings {
                suspension: Some(false),
                blocking: Some(false),
                must_suspend: false,
                must_block: false,
                must_crash: false,
            },
            parameters: Arc::from(sig_params),
            erased: Arc::from([]),
            borrowed: Arc::from(sig_borrowed),
            result: types.value_type(ret_ext),
            membership_requires: Arc::from([]),
            membership_ensures: Arc::from([]),
            termination_premises: Arc::from([]),
            content_ensures: Arc::from([]),
            requires: Arc::from([]),
            ensures: Arc::from([]),
            crashes,
            reaches: Ceiling::Authored(reach_ids.clone()),
            invokes: Ceiling::Authored(Vec::new()),
            termination,
            ranking: None,
        };

        let formal_info =
            FormalContractInfo::from_signature(&signature, meta_param_types.clone(), ret_ext);

        let raw_requires = machine
            .requires
            .checked_slice(view.prop_lists)
            .ok_or_else(|| {
                ExternalChiLowerError::with_span(
                    format!("machine {machine_index} has invalid requires range"),
                    machine_origin.span(),
                    &origins,
                )
            })?;
        let mut lowered_requires = Vec::with_capacity(raw_requires.len());
        for &prop_id in raw_requires {
            let prop_origin = origins.intern(view.get_prop_origin(prop_id), view);
            let prop =
                lower_proposition(prop_id, ClauseScope::Requires, view, &types, &formal_info)
                    .map_err(|msg| {
                        ExternalChiLowerError::with_span(msg, prop_origin.span(), &origins)
                    })?;
            lowered_requires.push(prop);
        }
        signature.requires = Arc::from(lowered_requires);

        let raw_ensures = machine
            .ensures
            .checked_slice(view.prop_lists)
            .ok_or_else(|| {
                ExternalChiLowerError::with_span(
                    format!("machine {machine_index} has invalid ensures range"),
                    machine_origin.span(),
                    &origins,
                )
            })?;
        let mut lowered_ensures = Vec::with_capacity(raw_ensures.len());
        for &prop_id in raw_ensures {
            let prop_origin = origins.intern(view.get_prop_origin(prop_id), view);
            let prop = lower_proposition(prop_id, ClauseScope::Ensures, view, &types, &formal_info)
                .map_err(|msg| {
                    ExternalChiLowerError::with_span(msg, prop_origin.span(), &origins)
                })?;
            lowered_ensures.push(prop);
        }
        signature.ensures = Arc::from(lowered_ensures);

        signature.ranking =
            lower_ranking(machine.ranking, view, &types, &formal_info, &mut origins).map_err(
                |msg| ExternalChiLowerError::with_span(msg, machine_origin.span(), &origins),
            )?;

        let machine_id = signatures.push(signature);
        let machine_name = view.str_text(machine.name).unwrap_or("chi_machine");
        local_machine_ids.push(machine_id);
        local_meta.push(CallableMeta {
            param_types: meta_param_types.into_boxed_slice(),
            param_borrows: meta_param_borrows.into_boxed_slice(),
            result_type: ret_ext,
            reaches: reach_ids.into_boxed_slice(),
        });
        local_formal_info.push(formal_info);
        machine_names_list.push((Box::from(machine_name), machine_id));
        if machine.is_public {
            public_machines_list.push(machine_id);
        }
    }

    // 3. Lower each machine body into `chi_internal::body::Body`.
    let imported_targets: Vec<CallTarget> = imported_boundary_ids
        .iter()
        .map(|&boundary| CallTarget::Boundary {
            boundary,
            installed_interrupt: None,
        })
        .collect();
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    let mut declarations: Vec<PlannedDeclaration> = Vec::with_capacity(view.machines.len());
    let mut names_table: IdTable<MachineId, MachineNames> = IdTable::default();

    for (machine_index, machine) in view.machines.iter().enumerate() {
        let machine_id = local_machine_ids[machine_index];
        let machine_origin = origins.intern(machine.origin, view);
        let machine_name = view.str_text(machine.name).unwrap_or("chi_machine");
        let params = machine
            .parameters
            .checked_slice(view.parameters)
            .expect("validated parameters");
        let formal_names: Vec<Box<str>> = params
            .iter()
            .map(|param| Box::from(view.str_text(param.name).unwrap_or("param")))
            .collect();

        let body = {
            let mut body_builder = MachineBodyBuilder {
                view,
                environment,
                resolved_nominals,
                types: &mut types,
                origins: &mut origins,
                local_machine_ids: &local_machine_ids,
                local_meta: &local_meta,
                imported_targets: &imported_targets,
                imported_meta: &imported_meta,
                machine,
                machine_return_type: local_meta[machine_index].result_type,
                param_types: &local_meta[machine_index].param_types,
                slots: signatures
                    .get(machine_id)
                    .expect("registered signature")
                    .parameters
                    .to_vec(),
                scoped_locals: Vec::new(),
                next_capture_index: 1,
            };
            body_builder.lower_machine_body()?
        };

        let pushed_id = bodies.push(body);
        debug_assert_eq!(pushed_id, machine_id);

        declarations.push(PlannedDeclaration {
            member_path: Some(Arc::from(format!("chi::{machine_name}"))),
            machine: machine_id,
            origin: Some(machine_origin),
            name: Arc::from(machine_name),
            state: Arc::from("entry"),
            nominal: None,
            scalar: None,
        });

        let pushed_names_id = names_table.push(MachineNames {
            machine: Box::from(machine_name),
            declared: machine_origin.span(),
            state: Box::from("entry"),
            formals: formal_names,
            ..MachineNames::default()
        });
        debug_assert_eq!(pushed_names_id, machine_id);
    }

    let entry_machine_id = local_machine_ids[entry_index];

    // 4. Run the shared Stage 05 elaboration and storage convergence pipeline!
    let mut elaboration = crate::elaboration::lower_side_table_program(
        &mut bodies,
        &mut signatures,
        crate::elaboration::SideTableProgramOptions {
            entry: Some(entry_machine_id),
            declarations: &mut declarations,
            records: Some(&types.records),
            boundaries: Some(&boundaries),
            record_declarations: &types.record_declarations,
            publication: terminal_codec::TerminalPublication::Portable,
            ..Default::default()
        },
    )
    .map_err(|refusal| ExternalChiLowerError::from_refusal(refusal, &origins))?;

    elaboration.names = names_table.into();

    // Register `ServiceDeclaration` rows for every declared reach name so Stage 06
    // validates all service reach ceilings cleanly.
    if !services.entries.is_empty() {
        let mut svc_identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        for (svc_name, svc_id) in &services.entries {
            let identity = svc_identities.intern(svc_name);
            elaboration
                .module
                .interfaces
                .services
                .push(ServiceDeclaration {
                    id: *svc_id,
                    identity,
                    parents: Vec::new(),
                });
        }
        elaboration.module.identities = svc_identities.build();
    }

    // Publish checked machine declarations so Stage 07 `publish_checked_program`
    // seals every machine with a deterministic contract commitment.
    crate::post_elaboration::publish_machine_declarations(
        &declarations,
        &signatures,
        &mut elaboration.module,
    )
    .map_err(|refusal| ExternalChiLowerError::from_refusal(refusal, &origins))?;

    // Publish exact operational envelopes for every lowered local machine and
    // imported boundary machine so Stage 06 effect-ceiling validation checks
    // every call and reach bound against the declared Chi contracts.
    {
        let mut machine_envelopes = Vec::with_capacity(local_machine_ids.len());
        for (machine_index, &machine_id) in local_machine_ids.iter().enumerate() {
            let mut service_reach = local_meta[machine_index].reaches.to_vec();
            service_reach.sort_unstable();
            service_reach.dedup();
            if let Some(terminal_machine) = elaboration
                .module
                .machines
                .iter_mut()
                .find(|row| row.id == machine_id)
            {
                terminal_machine.published_service_ceiling = service_reach.clone();
                if let Some(declared_reach) = terminal_machine.declared_service_reach.as_mut() {
                    declared_reach.sort_unstable();
                    declared_reach.dedup();
                }
            }
            let termination = terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            };
            machine_envelopes.push(Some(terminal_psi::TerminalMachineEnvelope {
                machine: machine_id,
                envelope: terminal_psi::TerminalCallableEnvelope {
                    service_reach,
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination,
                },
            }));
        }
        elaboration.module.execution.callables.machine_envelopes = machine_envelopes;

        let mut boundary_envelopes = Vec::with_capacity(imported_boundary_ids.len());
        for (import_index, &boundary_id) in imported_boundary_ids.iter().enumerate() {
            let mut service_reach = imported_meta[import_index].reaches.to_vec();
            service_reach.sort_unstable();
            service_reach.dedup();
            boundary_envelopes.push(Some(terminal_psi::TerminalBoundaryEnvelope {
                boundary: boundary_id,
                envelope: terminal_psi::TerminalCallableEnvelope {
                    service_reach,
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination: terminal_psi::TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    },
                },
            }));
        }
        elaboration.module.execution.callables.boundary_envelopes = boundary_envelopes;
    }

    // Finish storage elaboration (reference ends, displaced stores, affine cleanup
    // rosters, claims, write frames, and suspension crossings).
    crate::elaboration::finish_side_table_storage(
        entry_machine_id,
        &mut elaboration,
        crate::elaboration::FinishSideTableStorageOptions::default(),
    )
    .map_err(|refusal| ExternalChiLowerError::from_refusal(refusal, &origins))?;

    // Populate proof-scope callable declarations AFTER storage elaboration settles
    // each machine's final `CheckedMachineDeclaration`, so Stage 06 and native
    // export admission (`psi-to-code`) see identical declarations.
    crate::post_elaboration::populate_side_table_proof_scope(
        &mut elaboration,
        semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
        None,
    );

    Ok(LoweredExternalChi {
        elaboration,
        origin_table: origins,
        entry: entry_machine_id,
        machine_names: machine_names_list.into_boxed_slice(),
        public_machines: public_machines_list.into_boxed_slice(),
    })
}

pub(super) fn lower_crash_ceiling(causes: &[ChiCrashCause]) -> CrashCeiling {
    if causes.is_empty() {
        return CrashCeiling::DeclaredNone;
    }
    let mut routes = Vec::with_capacity(causes.len());
    for &cause in causes {
        let mapped = match cause {
            ChiCrashCause::Trap => CrashCause::Trap,
            ChiCrashCause::Abort => CrashCause::Abort,
        };
        if !routes
            .iter()
            .any(|row: &CrashRouteBucket| row.cause == mapped)
        {
            routes.push(CrashRouteBucket {
                cause: mapped,
                alternatives: vec![CrashRouteGuard::Truth],
            });
        }
    }
    CrashCeiling::Authored(routes)
}

pub(super) fn lower_parameter_carrier(
    position: usize,
    ext_type: ExternalTypeId,
    borrow_mode: ChiBorrowMode,
    types: &mut ExternalTypeContext,
) -> Result<(ValueType, Option<Borrowed>), String> {
    match types.kind(ext_type) {
        LoweredTypeKind::Reference {
            target_type,
            mutable,
            ..
        } => {
            let access = if mutable {
                ReferenceAccess::Mutable
            } else {
                ReferenceAccess::Shared
            };
            let referent_vt = types
                .value_type(target_type)
                .ok_or_else(|| "borrowed parameter target cannot be Unit".to_owned())?;
            let home = match referent_vt {
                ValueType::Scalar(scalar, qual) => {
                    let _ = types.intern_primitive_scalar_record(scalar, qual);
                    Some(scalar_home_identity(scalar, qual))
                }
                ValueType::Record(..) => None,
            };
            Ok((
                referent_vt,
                Some(Borrowed {
                    proof_fields: Arc::from([]),
                    position,
                    access,
                    referent: BorrowedReferent::Value,
                    regions: Regions::NONE,
                    home,
                }),
            ))
        }
        LoweredTypeKind::Slice { mutable, .. } => {
            let access = if mutable {
                ReferenceAccess::Mutable
            } else {
                ReferenceAccess::Shared
            };
            let slice_vt = types.slice_parameter_value_type(ext_type)?;
            Ok((
                slice_vt,
                Some(Borrowed {
                    proof_fields: Arc::from([]),
                    position,
                    access,
                    referent: BorrowedReferent::Slice,
                    regions: Regions::NONE,
                    home: None,
                }),
            ))
        }
        LoweredTypeKind::Scalar { .. }
        | LoweredTypeKind::FixedArray { .. }
        | LoweredTypeKind::LocalNominal { .. }
        | LoweredTypeKind::HostNominal { .. }
        | LoweredTypeKind::PackedVector { .. } => {
            let value_type = types
                .value_type(ext_type)
                .ok_or_else(|| "parameter cannot be Unit".to_owned())?;
            match borrow_mode {
                ChiBorrowMode::Owned => Ok((value_type, None)),
                ChiBorrowMode::SharedBorrow | ChiBorrowMode::MutableBorrow => {
                    let access = match borrow_mode {
                        ChiBorrowMode::SharedBorrow => ReferenceAccess::Shared,
                        ChiBorrowMode::MutableBorrow => ReferenceAccess::Mutable,
                        ChiBorrowMode::Owned => unreachable!(),
                    };
                    let home = match value_type {
                        ValueType::Scalar(scalar, qual) => {
                            let _ = types.intern_primitive_scalar_record(scalar, qual);
                            Some(scalar_home_identity(scalar, qual))
                        }
                        ValueType::Record(..) => None,
                    };
                    Ok((
                        value_type,
                        Some(Borrowed {
                            proof_fields: Arc::from([]),
                            position,
                            access,
                            referent: BorrowedReferent::Value,
                            regions: Regions::NONE,
                            home,
                        }),
                    ))
                }
            }
        }
        LoweredTypeKind::Unit => Err("machine parameter cannot have Unit type".to_owned()),
    }
}

pub(super) struct MachineBodyBuilder<'a> {
    pub(super) view: ChiModuleView<'a>,
    pub(super) environment: &'a ReceivingEnvironment,
    pub(super) resolved_nominals: &'a [chi::ResolvedHostNominalId],
    pub(super) types: &'a mut ExternalTypeContext,
    pub(super) origins: &'a mut ChiOriginTable,
    pub(super) local_machine_ids: &'a [MachineId],
    pub(super) local_meta: &'a [CallableMeta],
    pub(super) imported_targets: &'a [CallTarget],
    pub(super) imported_meta: &'a [CallableMeta],
    pub(super) machine: &'a ChiMachine,
    pub(super) machine_return_type: ExternalTypeId,
    pub(super) param_types: &'a [ExternalTypeId],
    pub(super) slots: Vec<ValueType>,
    pub(super) scoped_locals: Vec<Option<ScopedLocalBinding>>,
    pub(super) next_capture_index: u32,
}

impl MachineBodyBuilder<'_> {
    pub(super) fn new_for_machine<'a>(
        view: ChiModuleView<'a>,
        environment: &'a ReceivingEnvironment,
        resolved_nominals: &'a [chi::ResolvedHostNominalId],
        types: &'a mut ExternalTypeContext,
        origins: &'a mut ChiOriginTable,
        local_machine_ids: &'a [MachineId],
        local_meta: &'a [CallableMeta],
        imported_targets: &'a [CallTarget],
        imported_meta: &'a [CallableMeta],
        machine: &'a ChiMachine,
        machine_index: usize,
        signature: &Signature,
    ) -> MachineBodyBuilder<'a> {
        MachineBodyBuilder {
            view,
            environment,
            resolved_nominals,
            types,
            origins,
            local_machine_ids,
            local_meta,
            imported_targets,
            imported_meta,
            machine,
            machine_return_type: local_meta[machine_index].result_type,
            param_types: &local_meta[machine_index].param_types,
            slots: signature.parameters.to_vec(),
            scoped_locals: Vec::new(),
            next_capture_index: 1,
        }
    }

    fn alloc_slot(&mut self, value_type: ValueType) -> usize {
        let slot = self.slots.len();
        self.slots.push(value_type);
        slot
    }

    fn alloc_capture(&mut self) -> arena::Handle<CompletedValueCapture> {
        let index = self.next_capture_index;
        self.next_capture_index = self.next_capture_index.wrapping_add(1).max(1);
        arena::Handle::from_parts(index, 1)
    }

    fn fail(&self, message: impl Into<String>, source: SourceOrigin) -> ExternalChiLowerError {
        ExternalChiLowerError::with_span(message, source.span(), self.origins)
    }

    pub(super) fn lower_machine_body(&mut self) -> Result<Body, ExternalChiLowerError> {
        let body_stmts = self
            .machine
            .body_stmts
            .checked_slice(self.view.stmt_lists)
            .ok_or_else(|| {
                let source = self.origins.intern(self.machine.origin, self.view);
                self.fail("machine has invalid body_stmts range", source)
            })?;
        let mut statements = Vec::with_capacity(body_stmts.len() + 1);
        let terminated = self.lower_stmt_list(body_stmts, true, &mut statements)?;
        if !terminated {
            let source = self.origins.intern(self.machine.origin, self.view);
            if self.types.value_type(self.machine_return_type).is_none() {
                statements.push(Statement::Arm {
                    guard: ArmGuard::Always,
                    target: Target::Unit,
                    source,
                });
            } else {
                return Err(self.fail(
                    "non-Unit Chi machine falls off end without Return, Transition, or Crash",
                    source,
                ));
            }
        }
        Ok(Body {
            assembly_target_requirement: AsmTargetApplicability::default(),
            assembly_verbatim: false,
            slots: Arc::from(self.slots.clone()),
            statements: Arc::from(statements),
            has_selected_call: false,
        })
    }

    /// Lower a slice of Chi statements. Returns `true` if the block ended in a
    /// control-flow terminator (`Return`, `Transition`, `Crash`, or a tail `LocalMatch`).
    fn lower_stmt_list(
        &mut self,
        stmts: &[ChiStmtId],
        in_tail_position: bool,
        out: &mut Vec<Statement>,
    ) -> Result<bool, ExternalChiLowerError> {
        for (position, &stmt_id) in stmts.iter().enumerate() {
            let is_last = position + 1 == stmts.len();
            let stmt = self.view.get_stmt(stmt_id).ok_or_else(|| {
                ExternalChiLowerError::new(format!("invalid ChiStmtId({})", stmt_id.raw()), None)
            })?;
            let origin: ChiOrigin = self.view.get_stmt_origin(stmt_id);
            let source = self.origins.intern(origin, self.view);

            match stmt {
                ChiStmtKind::Let {
                    local_index,
                    value_type,
                    init,
                    ..
                } => {
                    let ext_type = self
                        .types
                        .lower_chi_type(
                            value_type,
                            self.view,
                            self.resolved_nominals,
                            self.environment,
                        )
                        .map_err(|msg| self.fail(msg, source))?;
                    let (init_expr, _) = self.lower_expr(init, out)?;
                    let Some(vt) = self.types.value_type(ext_type) else {
                        out.push(Statement::Evaluate {
                            expression: init_expr,
                            discards_result: true,
                        });
                        continue;
                    };
                    let body_slot = self.alloc_slot(vt);
                    let local_slot = local_index as usize;
                    if local_slot >= self.scoped_locals.len() {
                        self.scoped_locals.resize(local_slot + 1, None);
                    }
                    self.scoped_locals[local_slot] = Some(ScopedLocalBinding {
                        body_slot,
                        value_type: ext_type,
                    });
                    out.push(Statement::Bind {
                        slot: body_slot,
                        value: init_expr,
                    });
                }
                ChiStmtKind::AssignLocal { local_index, value } => {
                    let binding = self
                        .scoped_locals
                        .get(local_index as usize)
                        .copied()
                        .flatten()
                        .ok_or_else(|| {
                            self.fail(
                                format!("AssignLocal references undeclared local {local_index}"),
                                source,
                            )
                        })?;
                    let (val_expr, _) = self.lower_expr(value, out)?;
                    let dest_vt = self.types.value_type(binding.value_type);
                    let slot_home = match dest_vt {
                        Some(ValueType::Scalar(scalar, qual)) => {
                            let _ = self.types.intern_primitive_scalar_record(scalar, qual);
                            Some(scalar_home_identity(scalar, qual))
                        }
                        Some(ValueType::Record(..)) | None => None,
                    };
                    let destination =
                        Expression::new(ExpressionKind::Slot(binding.body_slot), dest_vt, source);
                    out.push(Statement::Store {
                        slot_home,
                        destination,
                        value: val_expr,
                        source,
                    });
                }
                ChiStmtKind::AssignField {
                    base,
                    field_name,
                    value,
                } => {
                    let field_text = self
                        .view
                        .str_text(field_name)
                        .ok_or_else(|| self.fail("AssignField has invalid field name", source))?;
                    let (base_expr, base_type) = self.lower_place_base(base, out)?;
                    let field_meta = self
                        .types
                        .field_meta(base_type, field_text)
                        .map_err(|msg| self.fail(msg, source))?
                        .clone();
                    let field_vt = self.types.value_type(field_meta.field_type);
                    let destination = Expression::new(
                        ExpressionKind::Field {
                            base: Arc::new(base_expr),
                            field: field_meta.field_index,
                        },
                        field_vt,
                        source,
                    );
                    let (val_expr, _) = self.lower_expr(value, out)?;
                    out.push(Statement::Store {
                        slot_home: None,
                        destination,
                        value: val_expr,
                        source,
                    });
                }
                ChiStmtKind::IndexStore { base, index, value } => {
                    let (base_expr, base_type) = self.lower_place_base(base, out)?;
                    let (index_expr, _) = self.lower_index_expr(index, out)?;
                    let (val_expr, _) = self.lower_expr(value, out)?;
                    let destination =
                        self.build_index_place(base_expr, base_type, index_expr, true, source)?;
                    out.push(Statement::Store {
                        slot_home: None,
                        destination,
                        value: val_expr,
                        source,
                    });
                }
                ChiStmtKind::ExprStmt { expr } => {
                    let (lowered_expr, _) = self.lower_expr(expr, out)?;
                    out.push(Statement::Evaluate {
                        expression: lowered_expr,
                        discards_result: true,
                    });
                }
                ChiStmtKind::Return { value } => {
                    let target = match value {
                        None => Target::Unit,
                        Some(val_id) => {
                            let (val_expr, _) = self.lower_expr(val_id, out)?;
                            if val_expr.result.is_none() {
                                out.push(Statement::Evaluate {
                                    expression: val_expr,
                                    discards_result: true,
                                });
                                Target::Unit
                            } else {
                                Target::Value(val_expr)
                            }
                        }
                    };
                    out.push(Statement::Arm {
                        guard: ArmGuard::Always,
                        target,
                        source,
                    });
                    return Ok(true);
                }
                ChiStmtKind::Transition { target, args } => {
                    let arg_ids = args
                        .checked_slice(self.view.expr_args)
                        .ok_or_else(|| self.fail("invalid Transition args range", source))?;
                    let (call_expr, _) = self.lower_call(target, arg_ids, source, out)?;
                    out.push(Statement::Arm {
                        guard: ArmGuard::Always,
                        target: Target::Value(call_expr),
                        source,
                    });
                    return Ok(true);
                }
                ChiStmtKind::Crash { cause } => {
                    let mapped = match cause {
                        ChiCrashCause::Trap => CrashCause::Trap,
                        ChiCrashCause::Abort => CrashCause::Abort,
                    };
                    out.push(Statement::Arm {
                        guard: ArmGuard::Always,
                        target: Target::Crash(mapped),
                        source,
                    });
                    return Ok(true);
                }
                ChiStmtKind::LocalMatch { scrutinee, arms } => {
                    let tail_match = in_tail_position && is_last;
                    let match_terminated =
                        self.lower_local_match(scrutinee, arms, tail_match, source, out)?;
                    if match_terminated {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    fn lower_local_match(
        &mut self,
        scrutinee: ChiExprId,
        arms_range: chi::ChiRange,
        tail_match: bool,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<bool, ExternalChiLowerError> {
        let (scrutinee_expr, scrutinee_type) = self.lower_expr(scrutinee, out)?;
        let arm_slice = arms_range
            .checked_slice(self.view.match_arms)
            .ok_or_else(|| self.fail("LocalMatch has invalid arms range", source))?;
        let capture = self.alloc_capture();
        let scrutinee_vt = scrutinee_expr.result;
        let saved_locals = self.scoped_locals.clone();

        let mut lowered_arms: Vec<(Selector, Expression)> = Vec::with_capacity(arm_slice.len());
        let mut default_arm: Option<Expression> = None;
        let mut all_arms_terminated = true;

        for arm in arm_slice {
            self.scoped_locals = saved_locals.clone();
            let arm_source = self.origins.intern(arm.origin, self.view);
            let mut arm_stmts = Vec::new();
            let selector_opt: Option<Selector> = match arm.pattern {
                ChiPattern::Wildcard => None,
                ChiPattern::BoolLiteral(flag) => Some(Selector::Value(Expression::new(
                    ExpressionKind::Boolean(flag),
                    scrutinee_vt,
                    arm_source,
                ))),
                ChiPattern::IntLiteral(value) => {
                    let LoweredTypeKind::Scalar { chi_scalar, .. } =
                        self.types.kind(scrutinee_type)
                    else {
                        return Err(
                            self.fail("integer match pattern on non-integer scrutinee", arm_source)
                        );
                    };
                    let lit = integer_value_for_chi(chi_scalar, value)
                        .map_err(|msg| self.fail(msg, arm_source))?;
                    Some(Selector::Value(Expression::new(
                        ExpressionKind::Integer(lit),
                        scrutinee_vt,
                        arm_source,
                    )))
                }
                ChiPattern::SumCase {
                    case_name,
                    binding_local,
                } => {
                    let case_text = self.view.str_text(case_name).ok_or_else(|| {
                        self.fail("SumCase pattern has invalid case name", arm_source)
                    })?;
                    let case_meta = self
                        .types
                        .case_meta(scrutinee_type, case_text)
                        .map_err(|msg| self.fail(msg, arm_source))?
                        .clone();
                    if let Some(local_index) = binding_local {
                        let payload_type = case_meta.payload_type.ok_or_else(|| {
                            self.fail(
                                format!("SumCase `{case_text}` has no payload to bind"),
                                arm_source,
                            )
                        })?;
                        let payload_vt = self
                            .types
                            .value_type(payload_type)
                            .ok_or_else(|| self.fail("sum payload cannot be Unit", arm_source))?;
                        let body_slot = self.alloc_slot(payload_vt);
                        let local_slot = local_index as usize;
                        if local_slot >= self.scoped_locals.len() {
                            self.scoped_locals.resize(local_slot + 1, None);
                        }
                        self.scoped_locals[local_slot] = Some(ScopedLocalBinding {
                            body_slot,
                            value_type: payload_type,
                        });
                        let payload_expr = Expression::new(
                            ExpressionKind::Payload {
                                base: Arc::new(Expression::new(
                                    ExpressionKind::SavedSubject(capture),
                                    scrutinee_vt,
                                    arm_source,
                                )),
                                case: case_meta.case_index,
                                field: 0,
                            },
                            Some(payload_vt),
                            arm_source,
                        );
                        arm_stmts.push(Statement::Bind {
                            slot: body_slot,
                            value: payload_expr,
                        });
                    }
                    Some(Selector::Case(CaseSelector::tag(case_meta.case_index)))
                }
            };

            let raw_arm_stmts = arm
                .body_stmts
                .checked_slice(self.view.stmt_lists)
                .ok_or_else(|| self.fail("match arm has invalid body_stmts range", arm_source))?;
            let arm_terminated = self.lower_stmt_list(raw_arm_stmts, tail_match, &mut arm_stmts)?;
            if !arm_terminated {
                all_arms_terminated = false;
            }
            let arm_value = if let Some(res_expr_id) = arm.result_expr {
                let (res_expr, _) = self.lower_expr(res_expr_id, &mut arm_stmts)?;
                if !arm_terminated {
                    arm_stmts.push(Statement::Evaluate {
                        expression: res_expr,
                        discards_result: true,
                    });
                }
                None
            } else {
                None
            };
            let arm_block = Expression::new(
                ExpressionKind::Block {
                    statements: Arc::from(arm_stmts),
                    value: arm_value,
                },
                None,
                arm_source,
            );
            match selector_opt {
                Some(selector) => lowered_arms.push((selector, arm_block)),
                None => {
                    if default_arm.is_none() {
                        default_arm = Some(arm_block);
                    }
                }
            }
        }
        self.scoped_locals = saved_locals;

        let match_expr = Expression::new(
            ExpressionKind::Match {
                subjects: Arc::from([MatchOperand {
                    capture,
                    value: scrutinee_expr,
                }]),
                arms: Arc::from(lowered_arms),
                default: default_arm.map(Arc::new),
            },
            None,
            source,
        );
        if tail_match && all_arms_terminated {
            out.push(Statement::Arm {
                guard: ArmGuard::Always,
                target: Target::Value(match_expr),
                source,
            });
            Ok(true)
        } else {
            out.push(Statement::Evaluate {
                expression: match_expr,
                discards_result: false,
            });
            Ok(false)
        }
    }

    fn lower_place_base(
        &mut self,
        expr_id: ChiExprId,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (expr, ext_ty) = self.lower_expr(expr_id, out)?;
        match self.types.kind(ext_ty) {
            LoweredTypeKind::Reference { target_type, .. } => {
                // If `expr` is already a `Slot(param)` for a borrowed formal, its slot type
                // in `chi_internal` is already the unwrapped referent (not `StorageShape::Reference`).
                if matches!(expr.kind, ExpressionKind::Slot(_))
                    && expr.result == self.types.value_type(target_type)
                {
                    Ok((expr, target_type))
                } else {
                    let target_vt = self.types.value_type(target_type);
                    let source = expr.source;
                    Ok((
                        Expression::new(
                            ExpressionKind::Referent(Arc::new(expr)),
                            target_vt,
                            source,
                        ),
                        target_type,
                    ))
                }
            }
            LoweredTypeKind::Unit
            | LoweredTypeKind::Scalar { .. }
            | LoweredTypeKind::FixedArray { .. }
            | LoweredTypeKind::Slice { .. }
            | LoweredTypeKind::LocalNominal { .. }
            | LoweredTypeKind::HostNominal { .. }
            | LoweredTypeKind::PackedVector { .. } => Ok((expr, ext_ty)),
        }
    }

    fn lower_index_expr(
        &mut self,
        index_id: ChiExprId,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (index_expr, index_ty) = self.lower_expr(index_id, out)?;
        let source = index_expr.source;
        let LoweredTypeKind::Scalar {
            scalar_type,
            qualification,
            ..
        } = self.types.kind(index_ty)
        else {
            return Err(self.fail("index expression must be a scalar integer", source));
        };
        let u64_ty = u64_scalar_type();
        let u64_ext = self
            .types
            .intern_scalar(
                ChiScalarType::U64,
                ChiSecrecy::Public,
                ChiOverflowPolicy::Exact,
            )
            .map_err(|msg| self.fail(msg, source))?;
        let mut expr = index_expr;
        if qualification.policy.is_some() {
            expr = Expression::new(
                ExpressionKind::Requalify(Arc::new(expr)),
                Some(ValueType::plain(scalar_type)),
                source,
            );
        }
        if scalar_type != u64_ty {
            expr = Expression::new(
                ExpressionKind::Cast(Arc::new(expr)),
                Some(ValueType::plain(u64_ty)),
                source,
            );
        }
        Ok((expr, u64_ext))
    }

    fn build_index_place(
        &mut self,
        base_expr: Expression,
        base_type: ExternalTypeId,
        index_expr: Expression,
        is_write: bool,
        source: SourceOrigin,
    ) -> Result<Expression, ExternalChiLowerError> {
        match self.types.kind(base_type) {
            LoweredTypeKind::Slice {
                element_type,
                is_byte_slice,
                ..
            } => {
                let primitive = if is_write {
                    CollectionPrimitive::Write
                } else {
                    CollectionPrimitive::Read
                };
                let contract = Arc::new(default_index_contract(primitive, None));
                let elem_vt = self.types.value_type(element_type);
                if is_byte_slice {
                    let u8_scalar = ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                    );
                    let elem_record = self
                        .types
                        .intern_primitive_scalar_record(u8_scalar, Qualification::NONE);
                    Ok(Expression::new(
                        ExpressionKind::ByteElement {
                            base: Arc::new(base_expr),
                            index: Arc::new(index_expr),
                            element: elem_record,
                            contract,
                        },
                        elem_vt,
                        source,
                    ))
                } else {
                    Ok(Expression::new(
                        ExpressionKind::Index {
                            base: Arc::new(base_expr),
                            index: Arc::new(index_expr),
                            contract,
                        },
                        elem_vt,
                        source,
                    ))
                }
            }
            LoweredTypeKind::FixedArray {
                element_type,
                length,
                ..
            } => {
                let primitive = if is_write {
                    CollectionPrimitive::WriteArray
                } else {
                    CollectionPrimitive::ReadArray
                };
                let extent =
                    ScalarTerm::integer_literal(u64_integer_type(), bignum::BigInt::from(length))
                        .ok();
                let contract = Arc::new(default_index_contract(primitive, extent));
                let elem_vt = self.types.value_type(element_type);
                Ok(Expression::new(
                    ExpressionKind::Index {
                        base: Arc::new(base_expr),
                        index: Arc::new(index_expr),
                        contract,
                    },
                    elem_vt,
                    source,
                ))
            }
            LoweredTypeKind::PackedVector {
                element,
                lanes,
                secrecy,
                ..
            } => {
                let primitive = if is_write {
                    CollectionPrimitive::WriteArray
                } else {
                    CollectionPrimitive::ReadArray
                };
                let extent = ScalarTerm::integer_literal(
                    u64_integer_type(),
                    bignum::BigInt::from(u64::from(lanes)),
                )
                .ok();
                let contract = Arc::new(default_index_contract(primitive, extent));
                let elem_ext = self
                    .types
                    .intern_scalar(element, secrecy, ChiOverflowPolicy::Exact)
                    .map_err(|msg| self.fail(msg, source))?;
                let elem_vt = self.types.value_type(elem_ext);
                Ok(Expression::new(
                    ExpressionKind::Index {
                        base: Arc::new(base_expr),
                        index: Arc::new(index_expr),
                        contract,
                    },
                    elem_vt,
                    source,
                ))
            }
            LoweredTypeKind::Unit
            | LoweredTypeKind::Scalar { .. }
            | LoweredTypeKind::Reference { .. }
            | LoweredTypeKind::LocalNominal { .. }
            | LoweredTypeKind::HostNominal { .. } => {
                Err(self.fail("indexing requires a slice or fixed array", source))
            }
        }
    }

    fn lower_expr(
        &mut self,
        expr_id: ChiExprId,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let expr_kind = self.view.get_expr(expr_id).ok_or_else(|| {
            ExternalChiLowerError::new(format!("invalid ChiExprId({})", expr_id.raw()), None)
        })?;
        let origin: ChiOrigin = self.view.get_expr_origin(expr_id);
        let source = self.origins.intern(origin, self.view);

        match expr_kind {
            ChiExprKind::ConstBool(flag) => {
                let bool_ty = self
                    .types
                    .intern_scalar(
                        ChiScalarType::Bool8,
                        ChiSecrecy::Public,
                        ChiOverflowPolicy::Exact,
                    )
                    .map_err(|msg| self.fail(msg, source))?;
                Ok((
                    Expression::new(
                        ExpressionKind::Boolean(flag),
                        self.types.value_type(bool_ty),
                        source,
                    ),
                    bool_ty,
                ))
            }
            ChiExprKind::ConstInt {
                value,
                scalar,
                secrecy,
                policy,
            } => {
                let int_ty = self
                    .types
                    .intern_scalar(scalar, secrecy, policy)
                    .map_err(|msg| self.fail(msg, source))?;
                let literal =
                    integer_value_for_chi(scalar, value).map_err(|msg| self.fail(msg, source))?;
                let plain_scalar =
                    lower_scalar_type(scalar).map_err(|msg| self.fail(msg, source))?;
                let mut expr = Expression::new(
                    ExpressionKind::Integer(literal),
                    Some(ValueType::plain(plain_scalar)),
                    source,
                );
                if secrecy == ChiSecrecy::Secret {
                    let target_vt = self.types.value_type(int_ty);
                    expr = Expression::new(
                        ExpressionKind::ScalarClassify(Arc::new(expr)),
                        target_vt,
                        source,
                    );
                }
                Ok((expr, int_ty))
            }
            ChiExprKind::ConstFloat { bits, scalar } => {
                let float_ty = self
                    .types
                    .intern_scalar(scalar, ChiSecrecy::Public, ChiOverflowPolicy::Exact)
                    .map_err(|msg| self.fail(msg, source))?;
                let ieee_val = match scalar {
                    ChiScalarType::F32 => IeeeFloatValue::Binary32(bits as u32),
                    ChiScalarType::F64 => IeeeFloatValue::Binary64(bits),
                    ChiScalarType::F16 => {
                        return Err(
                            self.fail("f16 constant is not supported in Terminal Psi yet", source)
                        );
                    }
                    ChiScalarType::Bool8
                    | ChiScalarType::U8
                    | ChiScalarType::U16
                    | ChiScalarType::U32
                    | ChiScalarType::U64
                    | ChiScalarType::U128
                    | ChiScalarType::Usize
                    | ChiScalarType::I8
                    | ChiScalarType::I16
                    | ChiScalarType::I32
                    | ChiScalarType::I64
                    | ChiScalarType::I128
                    | ChiScalarType::Isize => {
                        return Err(self.fail("ConstFloat requires a float scalar type", source));
                    }
                };
                Ok((
                    Expression::new(
                        ExpressionKind::Float(ieee_val),
                        self.types.value_type(float_ty),
                        source,
                    ),
                    float_ty,
                ))
            }
            ChiExprKind::Param(param_index) => {
                let slot = param_index as usize;
                let param_type = *self.param_types.get(slot).ok_or_else(|| {
                    self.fail(
                        format!("parameter index {param_index} out of range"),
                        source,
                    )
                })?;
                let slot_vt = self.slots.get(slot).copied();
                Ok((
                    Expression::new(ExpressionKind::Slot(slot), slot_vt, source),
                    param_type,
                ))
            }
            ChiExprKind::Local(local_index) => {
                let binding = self
                    .scoped_locals
                    .get(local_index as usize)
                    .copied()
                    .flatten()
                    .ok_or_else(|| {
                        self.fail(
                            format!("Local({local_index}) referenced before declaration"),
                            source,
                        )
                    })?;
                let slot_vt = self.slots.get(binding.body_slot).copied();
                Ok((
                    Expression::new(ExpressionKind::Slot(binding.body_slot), slot_vt, source),
                    binding.value_type,
                ))
            }
            ChiExprKind::Move(inner) => self.lower_expr(inner, out),
            ChiExprKind::Binary { op, left, right } => {
                self.lower_binary(op, left, right, source, out)
            }
            ChiExprKind::Unary { op, operand } => self.lower_unary(op, operand, source, out),
            ChiExprKind::Cast { operand, target } => self.lower_cast(operand, target, source, out),
            ChiExprKind::Classify { operand } => self.lower_classify(operand, source, out),
            ChiExprKind::Declassify {
                operand,
                service_import,
            } => self.lower_declassify(operand, service_import, source, out),
            ChiExprKind::Select {
                condition,
                when_true,
                when_false,
            } => self.lower_select(condition, when_true, when_false, source, out),
            ChiExprKind::SliceLength { slice } => {
                let (slice_expr, _) = self.lower_place_base(slice, out)?;
                let usize_ty = self
                    .types
                    .intern_scalar(
                        ChiScalarType::Usize,
                        ChiSecrecy::Public,
                        ChiOverflowPolicy::Exact,
                    )
                    .map_err(|msg| self.fail(msg, source))?;
                Ok((
                    Expression::new(
                        ExpressionKind::CollectionMeasure {
                            base: Arc::new(slice_expr),
                            measure: crate::declaration_selection::CollectionMeasure::Length,
                        },
                        self.types.value_type(usize_ty),
                        source,
                    ),
                    usize_ty,
                ))
            }
            ChiExprKind::IndexLoad { base, index } => {
                let (base_expr, base_type) = self.lower_place_base(base, out)?;
                let (index_expr, _) = self.lower_index_expr(index, out)?;
                let elem_type = match self.types.kind(base_type) {
                    LoweredTypeKind::Slice { element_type, .. }
                    | LoweredTypeKind::FixedArray { element_type, .. } => element_type,
                    LoweredTypeKind::PackedVector {
                        element, secrecy, ..
                    } => self
                        .types
                        .intern_scalar(element, secrecy, ChiOverflowPolicy::Exact)
                        .map_err(|msg| self.fail(msg, source))?,
                    LoweredTypeKind::Unit
                    | LoweredTypeKind::Scalar { .. }
                    | LoweredTypeKind::Reference { .. }
                    | LoweredTypeKind::LocalNominal { .. }
                    | LoweredTypeKind::HostNominal { .. } => {
                        return Err(self.fail("IndexLoad requires a slice or fixed array", source));
                    }
                };
                let place_expr =
                    self.build_index_place(base_expr, base_type, index_expr, false, source)?;
                Ok((place_expr, elem_type))
            }
            ChiExprKind::Subslice {
                base,
                start,
                end,
                mutable,
            } => self.lower_subslice(base, start, end, mutable, source, out),
            ChiExprKind::FieldRead { base, field_name } => {
                let field_text = self
                    .view
                    .str_text(field_name)
                    .ok_or_else(|| self.fail("FieldRead has invalid field name", source))?;
                let (base_expr, base_type) = self.lower_place_base(base, out)?;
                let field_meta = self
                    .types
                    .field_meta(base_type, field_text)
                    .map_err(|msg| self.fail(msg, source))?
                    .clone();
                let field_vt = self.types.value_type(field_meta.field_type);
                Ok((
                    Expression::new(
                        ExpressionKind::Field {
                            base: Arc::new(base_expr),
                            field: field_meta.field_index,
                        },
                        field_vt,
                        source,
                    ),
                    field_meta.field_type,
                ))
            }
            ChiExprKind::BorrowPlace { base, mutable } => {
                let (base_expr, base_type) = self.lower_place_base(base, out)?;
                let ref_type = self
                    .types
                    .intern_reference(base_type, mutable)
                    .map_err(|msg| self.fail(msg, source))?;
                let access = if mutable {
                    ReferenceAccess::Mutable
                } else {
                    ReferenceAccess::Shared
                };
                let home = match base_expr.result {
                    Some(ValueType::Scalar(scalar, qual)) => {
                        let _ = self.types.intern_primitive_scalar_record(scalar, qual);
                        Some(scalar_home_identity(scalar, qual))
                    }
                    Some(ValueType::Record(..)) | None => None,
                };
                Ok((
                    Expression::new(
                        ExpressionKind::Borrow {
                            access,
                            place: Arc::new(base_expr),
                            home,
                            window: None,
                        },
                        self.types.value_type(ref_type),
                        source,
                    ),
                    ref_type,
                ))
            }
            ChiExprKind::RecordLiteral {
                nominal_type,
                fields,
            } => {
                let nom_ext = self
                    .types
                    .lower_chi_type(
                        nominal_type,
                        self.view,
                        self.resolved_nominals,
                        self.environment,
                    )
                    .map_err(|msg| self.fail(msg, source))?;
                let inits = fields
                    .checked_slice(self.view.field_inits)
                    .ok_or_else(|| self.fail("RecordLiteral has invalid fields range", source))?;
                let mut lowered_fields = Vec::with_capacity(inits.len());
                for init in inits {
                    let field_name = self
                        .view
                        .str_text(init.field_name)
                        .ok_or_else(|| self.fail("RecordLiteral field has invalid name", source))?;
                    let field_index = self
                        .types
                        .field_meta(nom_ext, field_name)
                        .map_err(|msg| self.fail(msg, source))?
                        .field_index;
                    let (val_expr, _) = self.lower_expr(init.value, out)?;
                    lowered_fields.push((field_index, val_expr));
                }
                Ok((
                    Expression::new(
                        ExpressionKind::Record {
                            mutable_omission: None,
                            package_witnesses: Arc::from([]),
                            fields: Arc::from(lowered_fields),
                            erased: Arc::from([]),
                        },
                        self.types.value_type(nom_ext),
                        source,
                    ),
                    nom_ext,
                ))
            }
            ChiExprKind::SumLiteral {
                nominal_type,
                case_name,
                payload,
            } => {
                let nom_ext = self
                    .types
                    .lower_chi_type(
                        nominal_type,
                        self.view,
                        self.resolved_nominals,
                        self.environment,
                    )
                    .map_err(|msg| self.fail(msg, source))?;
                let case_text = self
                    .view
                    .str_text(case_name)
                    .ok_or_else(|| self.fail("SumLiteral has invalid case name", source))?;
                let case_index = self
                    .types
                    .case_meta(nom_ext, case_text)
                    .map_err(|msg| self.fail(msg, source))?
                    .case_index;
                let fields = if let Some(payload_id) = payload {
                    let (payload_expr, _) = self.lower_expr(payload_id, out)?;
                    vec![(0usize, payload_expr)]
                } else {
                    Vec::new()
                };
                Ok((
                    Expression::new(
                        ExpressionKind::Case {
                            mutable_omission: None,
                            case: case_index,
                            fields: Arc::from(fields),
                            erased: Arc::from([]),
                        },
                        self.types.value_type(nom_ext),
                        source,
                    ),
                    nom_ext,
                ))
            }
            ChiExprKind::ArrayLiteral {
                element_type,
                elements,
            } => {
                let elem_ext = self
                    .types
                    .lower_chi_type(
                        element_type,
                        self.view,
                        self.resolved_nominals,
                        self.environment,
                    )
                    .map_err(|msg| self.fail(msg, source))?;
                let elem_ids = elements
                    .checked_slice(self.view.expr_args)
                    .ok_or_else(|| self.fail("ArrayLiteral has invalid elements range", source))?;
                let arr_ext = self
                    .types
                    .intern_fixed_array(elem_ext, elem_ids.len() as u64)
                    .map_err(|msg| self.fail(msg, source))?;
                let mut lowered_elems = Vec::with_capacity(elem_ids.len());
                for &elem_id in elem_ids {
                    let (elem_expr, _) = self.lower_expr(elem_id, out)?;
                    lowered_elems.push(elem_expr);
                }
                Ok((
                    Expression::new(
                        ExpressionKind::Array {
                            elements: Arc::from(lowered_elems),
                        },
                        self.types.value_type(arr_ext),
                        source,
                    ),
                    arr_ext,
                ))
            }
            ChiExprKind::Call { target, args } => {
                let arg_ids = args
                    .checked_slice(self.view.expr_args)
                    .ok_or_else(|| self.fail("Call has invalid args range", source))?;
                self.lower_call(target, arg_ids, source, out)
            }
            ChiExprKind::SimdOp {
                op,
                args,
                lane_mask,
            } => {
                let arg_ids = args
                    .checked_slice(self.view.expr_args)
                    .ok_or_else(|| self.fail("SimdOp has invalid args range", source))?;
                self.lower_simd_op(op, arg_ids, lane_mask, source, out)
            }
        }
    }

    fn lower_binary(
        &mut self,
        op: ChiBinaryOp,
        left_id: ChiExprId,
        right_id: ChiExprId,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (left_expr, left_ty) = self.lower_expr(left_id, out)?;
        let (right_expr, right_ty) = self.lower_expr(right_id, out)?;
        let (
            LoweredTypeKind::Scalar {
                chi_scalar: left_scalar,
                chi_policy,
                qualification: left_qual,
                ..
            },
            LoweredTypeKind::Scalar {
                qualification: right_qual,
                ..
            },
        ) = (self.types.kind(left_ty), self.types.kind(right_ty))
        else {
            return Err(self.fail("binary expression requires scalar operands", source));
        };
        let combined_secrecy = if left_qual.secrecy.is_secret() || right_qual.secrecy.is_secret() {
            ChiSecrecy::Secret
        } else {
            ChiSecrecy::Public
        };

        // Short-circuit boolean operators.
        if matches!(op, ChiBinaryOp::LogAnd | ChiBinaryOp::LogOr) {
            let res_ty = self
                .types
                .intern_scalar(
                    ChiScalarType::Bool8,
                    combined_secrecy,
                    ChiOverflowPolicy::Exact,
                )
                .map_err(|msg| self.fail(msg, source))?;
            if combined_secrecy == ChiSecrecy::Secret {
                // Branchless secret boolean logic via ScalarSelect; constants must
                // remain public and be explicitly classified before entering secret ops.
                let public_bool_vt = Some(ValueType::plain(
                    lower_scalar_type(ChiScalarType::Bool8).expect("bool8 scalar"),
                ));
                let fallback = Expression::new(
                    ExpressionKind::ScalarClassify(Arc::new(Expression::new(
                        ExpressionKind::Boolean(op == ChiBinaryOp::LogOr),
                        public_bool_vt,
                        source,
                    ))),
                    self.types.value_type(res_ty),
                    source,
                );
                let (when_true, when_false) = if op == ChiBinaryOp::LogAnd {
                    (right_expr, fallback)
                } else {
                    (fallback, right_expr)
                };
                return Ok((
                    Expression::new(
                        ExpressionKind::ScalarSelect {
                            condition: Arc::new(left_expr),
                            when_true: Arc::new(when_true),
                            when_false: Arc::new(when_false),
                        },
                        self.types.value_type(res_ty),
                        source,
                    ),
                    res_ty,
                ));
            }
            return Ok((
                Expression::new(
                    ExpressionKind::ShortCircuit {
                        conjunction: op == ChiBinaryOp::LogAnd,
                        left: Arc::new(left_expr),
                        right: Arc::new(right_expr),
                    },
                    self.types.value_type(res_ty),
                    source,
                ),
                res_ty,
            ));
        }

        // Scalar IEEE float arithmetic lowered via packed 1-lane pad -> PackedFloatBinary -> extract lane 0.
        if left_scalar.is_float() {
            if matches!(
                op,
                ChiBinaryOp::Add | ChiBinaryOp::Sub | ChiBinaryOp::Mul | ChiBinaryOp::Div
            ) {
                return self.lower_scalar_float_binary(
                    op,
                    left_scalar,
                    left_expr,
                    right_expr,
                    source,
                    out,
                );
            }
            if matches!(
                op,
                ChiBinaryOp::Eq
                    | ChiBinaryOp::Ne
                    | ChiBinaryOp::Lt
                    | ChiBinaryOp::Le
                    | ChiBinaryOp::Gt
                    | ChiBinaryOp::Ge
            ) {
                return self.lower_scalar_float_compare(
                    op,
                    left_scalar,
                    left_expr,
                    right_expr,
                    source,
                    out,
                );
            }
        }

        let strict_op = match op {
            ChiBinaryOp::Add => Strict::Add,
            ChiBinaryOp::Sub => Strict::Subtract,
            ChiBinaryOp::Mul => Strict::Multiply,
            ChiBinaryOp::Div => Strict::Divide,
            ChiBinaryOp::Rem => Strict::Remainder,
            ChiBinaryOp::BitAnd => Strict::BitwiseAnd,
            ChiBinaryOp::BitOr => Strict::BitwiseOr,
            ChiBinaryOp::BitXor => Strict::BitwiseXor,
            ChiBinaryOp::Shl => Strict::ShiftLeft,
            ChiBinaryOp::Shr => Strict::ShiftRight,
            ChiBinaryOp::Eq => Strict::Equal,
            ChiBinaryOp::Ne => Strict::NotEqual,
            ChiBinaryOp::Lt => Strict::Less,
            ChiBinaryOp::Le => Strict::LessOrEqual,
            ChiBinaryOp::Gt => Strict::Greater,
            ChiBinaryOp::Ge => Strict::GreaterOrEqual,
            ChiBinaryOp::LogAnd | ChiBinaryOp::LogOr => unreachable!(),
        };

        let is_comparison = matches!(
            op,
            ChiBinaryOp::Eq
                | ChiBinaryOp::Ne
                | ChiBinaryOp::Lt
                | ChiBinaryOp::Le
                | ChiBinaryOp::Gt
                | ChiBinaryOp::Ge
        );
        let is_policy_op = matches!(
            op,
            ChiBinaryOp::Add
                | ChiBinaryOp::Sub
                | ChiBinaryOp::Mul
                | ChiBinaryOp::Div
                | ChiBinaryOp::Rem
                | ChiBinaryOp::Shl
                | ChiBinaryOp::Shr
        );
        let effective_policy = if is_policy_op {
            lower_overflow_policy(chi_policy, left_scalar).map_err(|msg| self.fail(msg, source))?
        } else {
            None
        };
        let res_ty = if is_comparison {
            self.types
                .intern_scalar(
                    ChiScalarType::Bool8,
                    combined_secrecy,
                    ChiOverflowPolicy::Exact,
                )
                .map_err(|msg| self.fail(msg, source))?
        } else {
            self.types
                .intern_scalar(left_scalar, combined_secrecy, chi_policy)
                .map_err(|msg| self.fail(msg, source))?
        };
        if op == ChiBinaryOp::Ne {
            let eq_expr = Expression::new(
                ExpressionKind::Strict {
                    operation: Strict::Equal,
                    policy: None,
                    left: Arc::new(left_expr),
                    right: Arc::new(right_expr),
                },
                self.types.value_type(res_ty),
                source,
            );
            return Ok((
                Expression::new(
                    ExpressionKind::Not(Arc::new(eq_expr)),
                    self.types.value_type(res_ty),
                    source,
                ),
                res_ty,
            ));
        }
        Ok((
            Expression::new(
                ExpressionKind::Strict {
                    operation: strict_op,
                    policy: effective_policy,
                    left: Arc::new(left_expr),
                    right: Arc::new(right_expr),
                },
                self.types.value_type(res_ty),
                source,
            ),
            res_ty,
        ))
    }

    fn lower_scalar_float_binary(
        &mut self,
        op: ChiBinaryOp,
        scalar: ChiScalarType,
        left_expr: Expression,
        right_expr: Expression,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (lanes, packed_op, zero_lit) = match (scalar, op) {
            (ChiScalarType::F32, ChiBinaryOp::Add) => (
                4u16,
                PackedFloatBinaryOperation::AddF32x4,
                IeeeFloatValue::Binary32(0),
            ),
            (ChiScalarType::F32, ChiBinaryOp::Sub) => (
                4u16,
                PackedFloatBinaryOperation::SubF32x4,
                IeeeFloatValue::Binary32(0),
            ),
            (ChiScalarType::F32, ChiBinaryOp::Mul) => (
                4u16,
                PackedFloatBinaryOperation::MulF32x4,
                IeeeFloatValue::Binary32(0),
            ),
            (ChiScalarType::F32, ChiBinaryOp::Div) => (
                4u16,
                PackedFloatBinaryOperation::DivF32x4,
                IeeeFloatValue::Binary32(0),
            ),
            (ChiScalarType::F64, ChiBinaryOp::Add) => (
                2u16,
                PackedFloatBinaryOperation::AddF64x2,
                IeeeFloatValue::Binary64(0),
            ),
            (ChiScalarType::F64, ChiBinaryOp::Sub) => (
                2u16,
                PackedFloatBinaryOperation::SubF64x2,
                IeeeFloatValue::Binary64(0),
            ),
            (ChiScalarType::F64, ChiBinaryOp::Mul) => (
                2u16,
                PackedFloatBinaryOperation::MulF64x2,
                IeeeFloatValue::Binary64(0),
            ),
            (ChiScalarType::F64, ChiBinaryOp::Div) => (
                2u16,
                PackedFloatBinaryOperation::DivF64x2,
                IeeeFloatValue::Binary64(0),
            ),
            _ => {
                return Err(self.fail(
                    format!("scalar float binary op {op:?} on {scalar:?} is not supported yet"),
                    source,
                ));
            }
        };
        let scalar_ext = self
            .types
            .intern_scalar(scalar, ChiSecrecy::Public, ChiOverflowPolicy::Exact)
            .map_err(|msg| self.fail(msg, source))?;
        let scalar_vt = self.types.value_type(scalar_ext).expect("float scalar");
        let vec_ext = self
            .types
            .intern_packed_vector(scalar, lanes, ChiSecrecy::Public)
            .map_err(|msg| self.fail(msg, source))?;
        let vec_vt = self.types.value_type(vec_ext).expect("packed vector");

        let build_padded = |first: Expression| -> Expression {
            let mut elems = Vec::with_capacity(usize::from(lanes));
            elems.push(first);
            for _ in 1..lanes {
                elems.push(Expression::new(
                    ExpressionKind::Float(zero_lit),
                    Some(scalar_vt),
                    source,
                ));
            }
            Expression::new(
                ExpressionKind::Array {
                    elements: Arc::from(elems),
                },
                Some(vec_vt),
                source,
            )
        };
        let left_slot = self.alloc_slot(vec_vt);
        out.push(Statement::Bind {
            slot: left_slot,
            value: build_padded(left_expr),
        });
        let right_slot = self.alloc_slot(vec_vt);
        out.push(Statement::Bind {
            slot: right_slot,
            value: build_padded(right_expr),
        });
        let packed_res = Expression::new(
            ExpressionKind::PackedInteger {
                obligations: Arc::from([]),
                operation: PackedIntegerOperation::FloatBinary(packed_op),
                operands: Arc::from([
                    Expression::new(
                        ExpressionKind::Borrow {
                            access: ReferenceAccess::Shared,
                            place: Arc::new(Expression::new(
                                ExpressionKind::Slot(left_slot),
                                Some(vec_vt),
                                source,
                            )),
                            home: None,
                            window: None,
                        },
                        Some(vec_vt),
                        source,
                    ),
                    Expression::new(
                        ExpressionKind::Borrow {
                            access: ReferenceAccess::Shared,
                            place: Arc::new(Expression::new(
                                ExpressionKind::Slot(right_slot),
                                Some(vec_vt),
                                source,
                            )),
                            home: None,
                            window: None,
                        },
                        Some(vec_vt),
                        source,
                    ),
                ]),
            },
            Some(vec_vt),
            source,
        );
        let res_slot = self.alloc_slot(vec_vt);
        out.push(Statement::Bind {
            slot: res_slot,
            value: packed_res,
        });
        let zero_idx = Expression::new(
            ExpressionKind::Integer(IntegerValue::Unsigned(0)),
            Some(ValueType::plain(u64_scalar_type())),
            source,
        );
        let extracted = self.build_index_place(
            Expression::new(ExpressionKind::Slot(res_slot), Some(vec_vt), source),
            vec_ext,
            zero_idx,
            false,
            source,
        )?;
        Ok((extracted, scalar_ext))
    }

    fn lower_scalar_float_compare(
        &mut self,
        op: ChiBinaryOp,
        scalar: ChiScalarType,
        left_expr: Expression,
        right_expr: Expression,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (swap_operands, negate_result, base_op) = match op {
            ChiBinaryOp::Eq => (false, false, ChiBinaryOp::Eq),
            ChiBinaryOp::Ne => (false, true, ChiBinaryOp::Eq),
            ChiBinaryOp::Lt => (false, false, ChiBinaryOp::Lt),
            ChiBinaryOp::Le => (false, false, ChiBinaryOp::Le),
            ChiBinaryOp::Gt => (true, false, ChiBinaryOp::Lt),
            ChiBinaryOp::Ge => (true, false, ChiBinaryOp::Le),
            _ => unreachable!(),
        };
        let (lanes, packed_op, zero_lit, mask_scalar) = match (scalar, base_op) {
            (ChiScalarType::F32, ChiBinaryOp::Eq) => (
                4u16,
                PackedFloatBinaryOperation::CmpEqF32x4,
                IeeeFloatValue::Binary32(0),
                ChiScalarType::U32,
            ),
            (ChiScalarType::F32, ChiBinaryOp::Lt) => (
                4u16,
                PackedFloatBinaryOperation::CmpLtF32x4,
                IeeeFloatValue::Binary32(0),
                ChiScalarType::U32,
            ),
            (ChiScalarType::F32, ChiBinaryOp::Le) => (
                4u16,
                PackedFloatBinaryOperation::CmpLeF32x4,
                IeeeFloatValue::Binary32(0),
                ChiScalarType::U32,
            ),
            (ChiScalarType::F64, ChiBinaryOp::Eq) => (
                2u16,
                PackedFloatBinaryOperation::CmpEqF64x2,
                IeeeFloatValue::Binary64(0),
                ChiScalarType::U64,
            ),
            (ChiScalarType::F64, ChiBinaryOp::Lt) => (
                2u16,
                PackedFloatBinaryOperation::CmpLtF64x2,
                IeeeFloatValue::Binary64(0),
                ChiScalarType::U64,
            ),
            (ChiScalarType::F64, ChiBinaryOp::Le) => (
                2u16,
                PackedFloatBinaryOperation::CmpLeF64x2,
                IeeeFloatValue::Binary64(0),
                ChiScalarType::U64,
            ),
            _ => {
                return Err(self.fail(
                    format!("scalar float compare op {op:?} on {scalar:?} is not supported yet"),
                    source,
                ));
            }
        };
        let (lhs_expr, rhs_expr) = if swap_operands {
            (right_expr, left_expr)
        } else {
            (left_expr, right_expr)
        };
        let scalar_ext = self
            .types
            .intern_scalar(scalar, ChiSecrecy::Public, ChiOverflowPolicy::Exact)
            .map_err(|msg| self.fail(msg, source))?;
        let scalar_vt = self.types.value_type(scalar_ext).expect("float scalar");
        let vec_ext = self
            .types
            .intern_packed_vector(scalar, lanes, ChiSecrecy::Public)
            .map_err(|msg| self.fail(msg, source))?;
        let vec_vt = self.types.value_type(vec_ext).expect("packed float vector");
        let mask_vec_ext = self
            .types
            .intern_packed_vector(mask_scalar, lanes, ChiSecrecy::Public)
            .map_err(|msg| self.fail(msg, source))?;
        let mask_vec_vt = self
            .types
            .value_type(mask_vec_ext)
            .expect("packed mask vector");
        let mask_elem_ext = self
            .types
            .intern_scalar(mask_scalar, ChiSecrecy::Public, ChiOverflowPolicy::Exact)
            .map_err(|msg| self.fail(msg, source))?;
        let mask_elem_vt = self
            .types
            .value_type(mask_elem_ext)
            .expect("mask lane scalar");
        let bool_ext = self
            .types
            .intern_scalar(
                ChiScalarType::Bool8,
                ChiSecrecy::Public,
                ChiOverflowPolicy::Exact,
            )
            .map_err(|msg| self.fail(msg, source))?;
        let bool_vt = self.types.value_type(bool_ext);

        let build_padded = |first: Expression| -> Expression {
            let mut elems = Vec::with_capacity(usize::from(lanes));
            elems.push(first);
            for _ in 1..lanes {
                elems.push(Expression::new(
                    ExpressionKind::Float(zero_lit),
                    Some(scalar_vt),
                    source,
                ));
            }
            Expression::new(
                ExpressionKind::Array {
                    elements: Arc::from(elems),
                },
                Some(vec_vt),
                source,
            )
        };
        let left_slot = self.alloc_slot(vec_vt);
        out.push(Statement::Bind {
            slot: left_slot,
            value: build_padded(lhs_expr),
        });
        let right_slot = self.alloc_slot(vec_vt);
        out.push(Statement::Bind {
            slot: right_slot,
            value: build_padded(rhs_expr),
        });
        let packed_res = Expression::new(
            ExpressionKind::PackedInteger {
                obligations: Arc::from([]),
                operation: PackedIntegerOperation::FloatBinary(packed_op),
                operands: Arc::from([
                    Expression::new(
                        ExpressionKind::Borrow {
                            access: ReferenceAccess::Shared,
                            place: Arc::new(Expression::new(
                                ExpressionKind::Slot(left_slot),
                                Some(vec_vt),
                                source,
                            )),
                            home: None,
                            window: None,
                        },
                        Some(vec_vt),
                        source,
                    ),
                    Expression::new(
                        ExpressionKind::Borrow {
                            access: ReferenceAccess::Shared,
                            place: Arc::new(Expression::new(
                                ExpressionKind::Slot(right_slot),
                                Some(vec_vt),
                                source,
                            )),
                            home: None,
                            window: None,
                        },
                        Some(vec_vt),
                        source,
                    ),
                ]),
            },
            Some(mask_vec_vt),
            source,
        );
        let res_slot = self.alloc_slot(mask_vec_vt);
        out.push(Statement::Bind {
            slot: res_slot,
            value: packed_res,
        });
        let zero_idx = Expression::new(
            ExpressionKind::Integer(IntegerValue::Unsigned(0)),
            Some(ValueType::plain(u64_scalar_type())),
            source,
        );
        let lane0 = self.build_index_place(
            Expression::new(ExpressionKind::Slot(res_slot), Some(mask_vec_vt), source),
            mask_vec_ext,
            zero_idx,
            false,
            source,
        )?;
        let zero_mask = Expression::new(
            ExpressionKind::Integer(IntegerValue::Unsigned(0)),
            Some(mask_elem_vt),
            source,
        );
        let eq_zero = Expression::new(
            ExpressionKind::Strict {
                operation: Strict::Equal,
                policy: None,
                left: Arc::new(lane0),
                right: Arc::new(zero_mask),
            },
            bool_vt,
            source,
        );
        let bool_expr = if negate_result {
            eq_zero
        } else {
            Expression::new(ExpressionKind::Not(Arc::new(eq_zero)), bool_vt, source)
        };
        Ok((bool_expr, bool_ext))
    }

    fn lower_unary(
        &mut self,
        op: ChiUnaryOp,
        operand_id: ChiExprId,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (operand_expr, operand_ty) = self.lower_expr(operand_id, out)?;
        let LoweredTypeKind::Scalar {
            chi_scalar,
            chi_policy,
            scalar_type,
            qualification,
        } = self.types.kind(operand_ty)
        else {
            return Err(self.fail("unary expression requires a scalar operand", source));
        };
        let result_vt = Some(ValueType::Scalar(scalar_type, qualification));
        let expr = match op {
            ChiUnaryOp::Not => Expression::new(
                ExpressionKind::Not(Arc::new(operand_expr)),
                result_vt,
                source,
            ),
            ChiUnaryOp::BitNot => Expression::new(
                ExpressionKind::BitwiseNot(Arc::new(operand_expr)),
                result_vt,
                source,
            ),
            ChiUnaryOp::Neg => {
                if chi_scalar.is_float() {
                    let zero_val = match chi_scalar {
                        ChiScalarType::F32 => IeeeFloatValue::Binary32(0),
                        ChiScalarType::F64 => IeeeFloatValue::Binary64(0),
                        ChiScalarType::Bool8
                        | ChiScalarType::U8
                        | ChiScalarType::U16
                        | ChiScalarType::U32
                        | ChiScalarType::U64
                        | ChiScalarType::U128
                        | ChiScalarType::I8
                        | ChiScalarType::I16
                        | ChiScalarType::I32
                        | ChiScalarType::I64
                        | ChiScalarType::I128
                        | ChiScalarType::Usize
                        | ChiScalarType::Isize
                        | ChiScalarType::F16 => {
                            return Err(self.fail("unsupported float negation carrier", source));
                        }
                    };
                    let zero_expr = Expression::new(
                        ExpressionKind::Float(zero_val),
                        Some(ValueType::plain(scalar_type)),
                        source,
                    );
                    return self.lower_scalar_float_binary(
                        ChiBinaryOp::Sub,
                        chi_scalar,
                        zero_expr,
                        operand_expr,
                        source,
                        out,
                    );
                }
                let neg_policy = lower_overflow_policy(chi_policy, chi_scalar)
                    .map_err(|msg| self.fail(msg, source))?;
                let zero = Expression::new(
                    ExpressionKind::Integer(IntegerValue::Signed(0)),
                    result_vt,
                    source,
                );
                Expression::new(
                    ExpressionKind::Strict {
                        operation: Strict::Subtract,
                        policy: neg_policy,
                        left: Arc::new(zero),
                        right: Arc::new(operand_expr),
                    },
                    result_vt,
                    source,
                )
            }
        };
        Ok((expr, operand_ty))
    }

    fn lower_cast(
        &mut self,
        operand_id: ChiExprId,
        target_id: chi::ChiTypeId,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (mut expr, src_ty) = self.lower_expr(operand_id, out)?;
        let dst_ty = self
            .types
            .lower_chi_type(
                target_id,
                self.view,
                self.resolved_nominals,
                self.environment,
            )
            .map_err(|msg| self.fail(msg, source))?;
        let (
            LoweredTypeKind::Scalar {
                scalar_type: src_scalar,
                qualification: src_qual,
                ..
            },
            LoweredTypeKind::Scalar {
                scalar_type: dst_scalar,
                qualification: dst_qual,
                ..
            },
        ) = (self.types.kind(src_ty), self.types.kind(dst_ty))
        else {
            return Err(self.fail("Cast requires scalar source and target types", source));
        };
        if src_scalar == dst_scalar && src_qual == dst_qual {
            return Ok((expr, dst_ty));
        }
        // Strip policy before carrier cast if changing scalar width/sign.
        if src_scalar != dst_scalar {
            if src_qual.policy.is_some() {
                expr = Expression::new(
                    ExpressionKind::Requalify(Arc::new(expr)),
                    Some(ValueType::Scalar(
                        src_scalar,
                        Qualification::NONE.with_secrecy(src_qual.secrecy),
                    )),
                    source,
                );
            }
            expr = Expression::new(
                ExpressionKind::Cast(Arc::new(expr)),
                Some(ValueType::Scalar(
                    dst_scalar,
                    Qualification::NONE.with_secrecy(src_qual.secrecy),
                )),
                source,
            );
        }
        if src_qual.policy != dst_qual.policy {
            expr = Expression::new(
                ExpressionKind::Requalify(Arc::new(expr)),
                Some(ValueType::Scalar(
                    dst_scalar,
                    Qualification {
                        secrecy: src_qual.secrecy,
                        policy: dst_qual.policy,
                        domains: crate::body::DomainSet::EMPTY,
                    },
                )),
                source,
            );
        }
        if !src_qual.secrecy.is_secret() && dst_qual.secrecy.is_secret() {
            expr = Expression::new(
                ExpressionKind::ScalarClassify(Arc::new(expr)),
                Some(ValueType::Scalar(dst_scalar, dst_qual)),
                source,
            );
        }
        Ok((expr, dst_ty))
    }

    fn lower_classify(
        &mut self,
        operand_id: ChiExprId,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (operand_expr, operand_ty) = self.lower_expr(operand_id, out)?;
        match self.types.kind(operand_ty) {
            LoweredTypeKind::Scalar {
                chi_scalar,
                chi_policy,
                scalar_type,
                qualification,
            } => {
                let secret_ty = self
                    .types
                    .intern_scalar(chi_scalar, ChiSecrecy::Secret, chi_policy)
                    .map_err(|msg| self.fail(msg, source))?;
                let secret_qual =
                    qualification.with_secrecy(semantic_vocabulary::ScalarSecrecy::Secret);
                Ok((
                    Expression::new(
                        ExpressionKind::ScalarClassify(Arc::new(operand_expr)),
                        Some(ValueType::Scalar(scalar_type, secret_qual)),
                        source,
                    ),
                    secret_ty,
                ))
            }
            LoweredTypeKind::PackedVector { element, lanes, .. } => {
                let secret_vec_ty = self
                    .types
                    .intern_packed_vector(element, lanes, ChiSecrecy::Secret)
                    .map_err(|msg| self.fail(msg, source))?;
                let src_vt = operand_expr.result.expect("packed vector");
                let vec_slot = self.alloc_slot(src_vt);
                out.push(Statement::Bind {
                    slot: vec_slot,
                    value: operand_expr,
                });
                let secret_elem_ty = self
                    .types
                    .intern_scalar(element, ChiSecrecy::Secret, ChiOverflowPolicy::Exact)
                    .map_err(|msg| self.fail(msg, source))?;
                let secret_elem_vt = self.types.value_type(secret_elem_ty);
                let mut elements = Vec::with_capacity(usize::from(lanes));
                for lane in 0..u64::from(lanes) {
                    let idx_expr = Expression::new(
                        ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(lane))),
                        Some(ValueType::plain(u64_scalar_type())),
                        source,
                    );
                    let lane_expr = self.build_index_place(
                        Expression::new(ExpressionKind::Slot(vec_slot), Some(src_vt), source),
                        operand_ty,
                        idx_expr,
                        false,
                        source,
                    )?;
                    elements.push(Expression::new(
                        ExpressionKind::ScalarClassify(Arc::new(lane_expr)),
                        secret_elem_vt,
                        source,
                    ));
                }
                Ok((
                    Expression::new(
                        ExpressionKind::Array {
                            elements: Arc::from(elements),
                        },
                        self.types.value_type(secret_vec_ty),
                        source,
                    ),
                    secret_vec_ty,
                ))
            }
            LoweredTypeKind::Unit
            | LoweredTypeKind::FixedArray { .. }
            | LoweredTypeKind::Slice { .. }
            | LoweredTypeKind::Reference { .. }
            | LoweredTypeKind::LocalNominal { .. }
            | LoweredTypeKind::HostNominal { .. } => Err(self.fail(
                "Classify requires a scalar or packed vector operand",
                source,
            )),
        }
    }

    fn lower_declassify(
        &mut self,
        operand_id: ChiExprId,
        service_import: u32,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (operand_expr, operand_ty) = self.lower_expr(operand_id, out)?;
        let meta = self
            .imported_meta
            .get(service_import as usize)
            .ok_or_else(|| {
                self.fail(
                    format!("Declassify references invalid service import {service_import}"),
                    source,
                )
            })?;
        let service_id = meta.reaches.first().copied().ok_or_else(|| {
            self.fail(
                "Declassify service import declares no service reach authority",
                source,
            )
        })?;
        match self.types.kind(operand_ty) {
            LoweredTypeKind::Scalar {
                chi_scalar,
                chi_policy,
                scalar_type,
                qualification,
            } => {
                let pub_ty = self
                    .types
                    .intern_scalar(chi_scalar, ChiSecrecy::Public, chi_policy)
                    .map_err(|msg| self.fail(msg, source))?;
                let pub_qual =
                    qualification.with_secrecy(semantic_vocabulary::ScalarSecrecy::Public);
                Ok((
                    Expression::new(
                        ExpressionKind::ScalarDeclassify {
                            value: Arc::new(operand_expr),
                            service: service_id,
                        },
                        Some(ValueType::Scalar(scalar_type, pub_qual)),
                        source,
                    ),
                    pub_ty,
                ))
            }
            LoweredTypeKind::PackedVector { element, lanes, .. } => {
                let pub_vec_ty = self
                    .types
                    .intern_packed_vector(element, lanes, ChiSecrecy::Public)
                    .map_err(|msg| self.fail(msg, source))?;
                let src_vt = operand_expr.result.expect("packed vector");
                let vec_slot = self.alloc_slot(src_vt);
                out.push(Statement::Bind {
                    slot: vec_slot,
                    value: operand_expr,
                });
                let pub_elem_ty = self
                    .types
                    .intern_scalar(element, ChiSecrecy::Public, ChiOverflowPolicy::Exact)
                    .map_err(|msg| self.fail(msg, source))?;
                let pub_elem_vt = self.types.value_type(pub_elem_ty);
                let mut elements = Vec::with_capacity(usize::from(lanes));
                for lane in 0..u64::from(lanes) {
                    let idx_expr = Expression::new(
                        ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(lane))),
                        Some(ValueType::plain(u64_scalar_type())),
                        source,
                    );
                    let lane_expr = self.build_index_place(
                        Expression::new(ExpressionKind::Slot(vec_slot), Some(src_vt), source),
                        operand_ty,
                        idx_expr,
                        false,
                        source,
                    )?;
                    elements.push(Expression::new(
                        ExpressionKind::ScalarDeclassify {
                            value: Arc::new(lane_expr),
                            service: service_id,
                        },
                        pub_elem_vt,
                        source,
                    ));
                }
                Ok((
                    Expression::new(
                        ExpressionKind::Array {
                            elements: Arc::from(elements),
                        },
                        self.types.value_type(pub_vec_ty),
                        source,
                    ),
                    pub_vec_ty,
                ))
            }
            LoweredTypeKind::Unit
            | LoweredTypeKind::FixedArray { .. }
            | LoweredTypeKind::Slice { .. }
            | LoweredTypeKind::Reference { .. }
            | LoweredTypeKind::LocalNominal { .. }
            | LoweredTypeKind::HostNominal { .. } => Err(self.fail(
                "Declassify requires a scalar or packed vector operand",
                source,
            )),
        }
    }

    fn lower_select(
        &mut self,
        cond_id: ChiExprId,
        true_id: ChiExprId,
        false_id: ChiExprId,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (cond_expr, cond_ty) = self.lower_expr(cond_id, out)?;
        let (true_expr, true_ty) = self.lower_expr(true_id, out)?;
        let (false_expr, false_ty) = self.lower_expr(false_id, out)?;
        let cond_secret = matches!(
            self.types.kind(cond_ty),
            LoweredTypeKind::Scalar { qualification, .. } if qualification.secrecy.is_secret()
        );
        match (self.types.kind(true_ty), self.types.kind(false_ty)) {
            (
                LoweredTypeKind::Scalar {
                    chi_scalar,
                    chi_policy,
                    qualification: true_qual,
                    ..
                },
                LoweredTypeKind::Scalar {
                    qualification: false_qual,
                    ..
                },
            ) => {
                let res_secrecy = if cond_secret
                    || true_qual.secrecy.is_secret()
                    || false_qual.secrecy.is_secret()
                {
                    ChiSecrecy::Secret
                } else {
                    ChiSecrecy::Public
                };
                let res_ty = self
                    .types
                    .intern_scalar(chi_scalar, res_secrecy, chi_policy)
                    .map_err(|msg| self.fail(msg, source))?;
                if res_secrecy == ChiSecrecy::Public {
                    // Evaluate both arms eagerly so `Select` preserves strict
                    // evaluation semantics while lowering through portable Psi
                    // (and native `csel`) without emitting secret-only ops.
                    let true_vt = true_expr.result.expect("public select true scalar");
                    let false_vt = false_expr.result.expect("public select false scalar");
                    let true_slot = self.alloc_slot(true_vt);
                    let false_slot = self.alloc_slot(false_vt);
                    out.push(Statement::Bind {
                        slot: true_slot,
                        value: true_expr,
                    });
                    out.push(Statement::Bind {
                        slot: false_slot,
                        value: false_expr,
                    });
                    let cond_vt = cond_expr.result;
                    let capture = self.alloc_capture();
                    let arm_true = (
                        Selector::Value(Expression::new(
                            ExpressionKind::Boolean(true),
                            cond_vt,
                            source,
                        )),
                        Expression::new(ExpressionKind::Slot(true_slot), Some(true_vt), source),
                    );
                    let default_false =
                        Expression::new(ExpressionKind::Slot(false_slot), Some(false_vt), source);
                    return Ok((
                        Expression::new(
                            ExpressionKind::Match {
                                subjects: Arc::from([MatchOperand {
                                    capture,
                                    value: cond_expr,
                                }]),
                                arms: Arc::from([arm_true]),
                                default: Some(Arc::new(default_false)),
                            },
                            self.types.value_type(res_ty),
                            source,
                        ),
                        res_ty,
                    ));
                }
                Ok((
                    Expression::new(
                        ExpressionKind::ScalarSelect {
                            condition: Arc::new(cond_expr),
                            when_true: Arc::new(true_expr),
                            when_false: Arc::new(false_expr),
                        },
                        self.types.value_type(res_ty),
                        source,
                    ),
                    res_ty,
                ))
            }
            (
                LoweredTypeKind::PackedVector {
                    element,
                    lanes,
                    secrecy: sec_t,
                    ..
                },
                LoweredTypeKind::PackedVector { secrecy: sec_f, .. },
            ) => {
                let res_secrecy = if cond_secret {
                    ChiSecrecy::Secret
                } else {
                    sec_t.join(sec_f)
                };
                let res_ty = self
                    .types
                    .intern_packed_vector(element, lanes, res_secrecy)
                    .map_err(|msg| self.fail(msg, source))?;
                let cond_vt = cond_expr.result.expect("cond scalar");
                let cond_slot = self.alloc_slot(cond_vt);
                out.push(Statement::Bind {
                    slot: cond_slot,
                    value: cond_expr,
                });
                let true_vt = true_expr.result.expect("true vector");
                let true_slot = self.alloc_slot(true_vt);
                out.push(Statement::Bind {
                    slot: true_slot,
                    value: true_expr,
                });
                let false_vt = false_expr.result.expect("false vector");
                let false_slot = self.alloc_slot(false_vt);
                out.push(Statement::Bind {
                    slot: false_slot,
                    value: false_expr,
                });
                let elem_ty = self
                    .types
                    .intern_scalar(element, res_secrecy, ChiOverflowPolicy::Exact)
                    .map_err(|msg| self.fail(msg, source))?;
                let elem_vt = self.types.value_type(elem_ty);
                let mut elements = Vec::with_capacity(usize::from(lanes));
                for lane in 0..u64::from(lanes) {
                    let idx_a = Expression::new(
                        ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(lane))),
                        Some(ValueType::plain(u64_scalar_type())),
                        source,
                    );
                    let idx_b = Expression::new(
                        ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(lane))),
                        Some(ValueType::plain(u64_scalar_type())),
                        source,
                    );
                    let lane_true = self.build_index_place(
                        Expression::new(ExpressionKind::Slot(true_slot), Some(true_vt), source),
                        true_ty,
                        idx_a,
                        false,
                        source,
                    )?;
                    let lane_false = self.build_index_place(
                        Expression::new(ExpressionKind::Slot(false_slot), Some(false_vt), source),
                        false_ty,
                        idx_b,
                        false,
                        source,
                    )?;
                    elements.push(Expression::new(
                        ExpressionKind::ScalarSelect {
                            condition: Arc::new(Expression::new(
                                ExpressionKind::Slot(cond_slot),
                                Some(cond_vt),
                                source,
                            )),
                            when_true: Arc::new(lane_true),
                            when_false: Arc::new(lane_false),
                        },
                        elem_vt,
                        source,
                    ));
                }
                Ok((
                    Expression::new(
                        ExpressionKind::Array {
                            elements: Arc::from(elements),
                        },
                        self.types.value_type(res_ty),
                        source,
                    ),
                    res_ty,
                ))
            }
            _ => Err(self.fail(
                "Select requires matching scalar or packed vector arms",
                source,
            )),
        }
    }

    fn lower_subslice(
        &mut self,
        base_id: ChiExprId,
        start_id: ChiExprId,
        end_id: ChiExprId,
        mutable: bool,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (base_expr, base_type) = self.lower_place_base(base_id, out)?;
        let (start_expr, _) = self.lower_index_expr(start_id, out)?;
        let (end_expr, _) = self.lower_index_expr(end_id, out)?;
        let (view_base, result_slice_type) = match self.types.kind(base_type) {
            LoweredTypeKind::Slice {
                element_type,
                mutable: base_mut,
                ..
            } => {
                let target_slice = self
                    .types
                    .intern_slice(element_type, mutable)
                    .map_err(|msg| self.fail(msg, source))?;
                if base_mut == mutable {
                    (base_expr, target_slice)
                } else {
                    // Downgrade mutable slice to shared view before subslicing.
                    let (elem_record, _) = self
                        .types
                        .storage_record_for_element(element_type)
                        .map_err(|msg| self.fail(msg, source))?;
                    let view_expr = Expression::new(
                        ExpressionKind::CollectionView {
                            base: Arc::new(base_expr),
                            access: ReferenceAccess::Shared,
                            element: elem_record,
                            contract: None,
                        },
                        self.types.value_type(target_slice),
                        source,
                    );
                    (view_expr, target_slice)
                }
            }
            LoweredTypeKind::FixedArray { element_type, .. } => {
                let target_slice = self
                    .types
                    .intern_slice(element_type, mutable)
                    .map_err(|msg| self.fail(msg, source))?;
                let (elem_record, _) = self
                    .types
                    .storage_record_for_element(element_type)
                    .map_err(|msg| self.fail(msg, source))?;
                let access = if mutable {
                    ReferenceAccess::Mutable
                } else {
                    ReferenceAccess::Shared
                };
                let view_expr = Expression::new(
                    ExpressionKind::CollectionView {
                        base: Arc::new(base_expr),
                        access,
                        element: elem_record,
                        contract: None,
                    },
                    self.types.value_type(target_slice),
                    source,
                );
                (view_expr, target_slice)
            }
            LoweredTypeKind::Unit
            | LoweredTypeKind::Scalar { .. }
            | LoweredTypeKind::Reference { .. }
            | LoweredTypeKind::LocalNominal { .. }
            | LoweredTypeKind::HostNominal { .. }
            | LoweredTypeKind::PackedVector { .. } => {
                return Err(self.fail("Subslice requires a slice or fixed array base", source));
            }
        };
        let contract = Arc::new(default_range_contract());
        Ok((
            Expression::new(
                ExpressionKind::CollectionSubslice {
                    base: Arc::new(view_base),
                    start: Some(Arc::new(start_expr)),
                    end: Some(Arc::new(end_expr)),
                    contract,
                },
                self.types.value_type(result_slice_type),
                source,
            ),
            result_slice_type,
        ))
    }

    fn lower_call(
        &mut self,
        target: ChiCallTarget,
        arg_ids: &[ChiExprId],
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let (call_target, callee_meta) = match target {
            ChiCallTarget::LocalMachine(index) | ChiCallTarget::NestedMachine(index) => {
                let machine_id = *self.local_machine_ids.get(index as usize).ok_or_else(|| {
                    self.fail(format!("invalid callee machine index {index}"), source)
                })?;
                let meta = self.local_meta[index as usize].clone();
                (CallTarget::Machine(machine_id), meta)
            }
            ChiCallTarget::ImportedMachine(index) => {
                let target = self
                    .imported_targets
                    .get(index as usize)
                    .ok_or_else(|| {
                        self.fail(format!("invalid imported machine index {index}"), source)
                    })?
                    .clone();
                let meta = self.imported_meta[index as usize].clone();
                (target, meta)
            }
        };

        let mut lowered_args = Vec::with_capacity(arg_ids.len());
        for (position, &arg_id) in arg_ids.iter().enumerate() {
            let expected_borrow = callee_meta.param_borrows.get(position).copied().flatten();
            let (arg_expr, arg_ty) = self.lower_expr(arg_id, out)?;
            let arg_source = arg_expr.source;
            let final_arg = match expected_borrow {
                None => arg_expr,
                Some(access) => {
                    // Already a `Borrow`? Keep it with the matching access.
                    if matches!(arg_expr.kind, ExpressionKind::Borrow { .. }) {
                        arg_expr
                    } else {
                        let unwrapped_expr =
                            if matches!(self.types.kind(arg_ty), LoweredTypeKind::Reference { .. })
                            {
                                let target_ty = self.types.unwrap_ref(arg_ty);
                                if matches!(arg_expr.kind, ExpressionKind::Slot(_))
                                    && arg_expr.result == self.types.value_type(target_ty)
                                {
                                    arg_expr
                                } else {
                                    Expression::new(
                                        ExpressionKind::Referent(Arc::new(arg_expr)),
                                        self.types.value_type(target_ty),
                                        arg_source,
                                    )
                                }
                            } else {
                                arg_expr
                            };
                        let result_vt = unwrapped_expr.result;
                        let home = match result_vt {
                            Some(ValueType::Scalar(scalar, qual)) => {
                                let _ = self.types.intern_primitive_scalar_record(scalar, qual);
                                Some(scalar_home_identity(scalar, qual))
                            }
                            Some(ValueType::Record(..)) | None => None,
                        };
                        Expression::new(
                            ExpressionKind::Borrow {
                                access,
                                place: Arc::new(unwrapped_expr),
                                home,
                                window: None,
                            },
                            result_vt,
                            arg_source,
                        )
                    }
                }
            };
            lowered_args.push(final_arg);
        }

        let result_vt = self.types.value_type(callee_meta.result_type);
        Ok((
            Expression::new(
                ExpressionKind::Call {
                    callee: call_target,
                    required_contract: None,
                    static_reach_binding: None,
                    static_reach_arguments: Arc::from([]),
                    forwarded_binders: Arc::from([]),
                    proof_arguments: Arc::from([]),
                    arguments: Arc::from(lowered_args),
                    designated: None,
                },
                result_vt,
                source,
            ),
            callee_meta.result_type,
        ))
    }

    fn lower_simd_op(
        &mut self,
        op: ChiSimdOp,
        arg_ids: &[ChiExprId],
        lane_mask: u32,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let mut lowered_args = Vec::with_capacity(arg_ids.len());
        let mut arg_types = Vec::with_capacity(arg_ids.len());
        for &arg_id in arg_ids {
            let (expr, ty) = self.lower_expr(arg_id, out)?;
            lowered_args.push(expr);
            arg_types.push(ty);
        }

        match op {
            ChiSimdOp::Splat => {
                let lanes = lane_mask as u16;
                let LoweredTypeKind::Scalar {
                    chi_scalar,
                    qualification,
                    ..
                } = self.types.kind(arg_types[0])
                else {
                    return Err(self.fail("Splat operand must be a scalar", source));
                };
                let secrecy = if qualification.secrecy.is_secret() {
                    ChiSecrecy::Secret
                } else {
                    ChiSecrecy::Public
                };
                let vec_ext = self
                    .types
                    .intern_packed_vector(chi_scalar, lanes, secrecy)
                    .map_err(|msg| self.fail(msg, source))?;
                let scalar_vt = lowered_args[0].result.expect("scalar");
                let scalar_slot = self.alloc_slot(scalar_vt);
                out.push(Statement::Bind {
                    slot: scalar_slot,
                    value: lowered_args.remove(0),
                });
                let mut elements = Vec::with_capacity(usize::from(lanes));
                for _ in 0..lanes {
                    elements.push(Expression::new(
                        ExpressionKind::Slot(scalar_slot),
                        Some(scalar_vt),
                        source,
                    ));
                }
                Ok((
                    Expression::new(
                        ExpressionKind::Array {
                            elements: Arc::from(elements),
                        },
                        self.types.value_type(vec_ext),
                        source,
                    ),
                    vec_ext,
                ))
            }
            ChiSimdOp::ExtractLane => {
                let LoweredTypeKind::PackedVector {
                    element, secrecy, ..
                } = self.types.kind(arg_types[0])
                else {
                    return Err(self.fail("ExtractLane operand must be a PackedVector", source));
                };
                let elem_ext = self
                    .types
                    .intern_scalar(element, secrecy, ChiOverflowPolicy::Exact)
                    .map_err(|msg| self.fail(msg, source))?;
                let vec_vt = lowered_args[0].result.expect("packed vector");
                let vec_slot = self.alloc_slot(vec_vt);
                out.push(Statement::Bind {
                    slot: vec_slot,
                    value: lowered_args.remove(0),
                });
                let idx_expr = Expression::new(
                    ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(lane_mask))),
                    Some(ValueType::plain(u64_scalar_type())),
                    source,
                );
                let extracted = self.build_index_place(
                    Expression::new(ExpressionKind::Slot(vec_slot), Some(vec_vt), source),
                    arg_types[0],
                    idx_expr,
                    false,
                    source,
                )?;
                Ok((extracted, elem_ext))
            }
            ChiSimdOp::InsertLane => {
                let LoweredTypeKind::PackedVector {
                    element,
                    lanes,
                    secrecy: vec_sec,
                    ..
                } = self.types.kind(arg_types[0])
                else {
                    return Err(self.fail("InsertLane base must be a PackedVector", source));
                };
                let val_sec = match self.types.kind(arg_types[1]) {
                    LoweredTypeKind::Scalar { qualification, .. } => {
                        if qualification.secrecy.is_secret() {
                            ChiSecrecy::Secret
                        } else {
                            ChiSecrecy::Public
                        }
                    }
                    LoweredTypeKind::Unit
                    | LoweredTypeKind::FixedArray { .. }
                    | LoweredTypeKind::Slice { .. }
                    | LoweredTypeKind::Reference { .. }
                    | LoweredTypeKind::LocalNominal { .. }
                    | LoweredTypeKind::HostNominal { .. }
                    | LoweredTypeKind::PackedVector { .. } => {
                        return Err(self.fail("InsertLane value must be a scalar", source));
                    }
                };
                let res_sec = vec_sec.join(val_sec);
                let res_ext = self
                    .types
                    .intern_packed_vector(element, lanes, res_sec)
                    .map_err(|msg| self.fail(msg, source))?;
                let vec_vt = lowered_args[0].result.expect("packed vector");
                let val_vt = lowered_args[1].result.expect("scalar");
                let vec_slot = self.alloc_slot(vec_vt);
                let val_slot = self.alloc_slot(val_vt);
                let val_expr = lowered_args.pop().expect("val");
                let vec_expr = lowered_args.pop().expect("vec");
                out.push(Statement::Bind {
                    slot: vec_slot,
                    value: vec_expr,
                });
                out.push(Statement::Bind {
                    slot: val_slot,
                    value: val_expr,
                });
                let mut elements = Vec::with_capacity(usize::from(lanes));
                for lane in 0..u32::from(lanes) {
                    if lane == lane_mask {
                        elements.push(Expression::new(
                            ExpressionKind::Slot(val_slot),
                            Some(val_vt),
                            source,
                        ));
                    } else {
                        let idx_expr = Expression::new(
                            ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(lane))),
                            Some(ValueType::plain(u64_scalar_type())),
                            source,
                        );
                        elements.push(self.build_index_place(
                            Expression::new(ExpressionKind::Slot(vec_slot), Some(vec_vt), source),
                            arg_types[0],
                            idx_expr,
                            false,
                            source,
                        )?);
                    }
                }
                Ok((
                    Expression::new(
                        ExpressionKind::Array {
                            elements: Arc::from(elements),
                        },
                        self.types.value_type(res_ext),
                        source,
                    ),
                    res_ext,
                ))
            }
            ChiSimdOp::Shuffle => {
                let (
                    LoweredTypeKind::PackedVector {
                        element,
                        lanes,
                        secrecy: sec_a,
                        ..
                    },
                    LoweredTypeKind::PackedVector { secrecy: sec_b, .. },
                ) = (self.types.kind(arg_types[0]), self.types.kind(arg_types[1]))
                else {
                    return Err(self.fail("Shuffle requires two PackedVectors", source));
                };
                let res_ext = self
                    .types
                    .intern_packed_vector(element, lanes, sec_a.join(sec_b))
                    .map_err(|msg| self.fail(msg, source))?;
                let right_expr = lowered_args.pop().expect("right");
                let left_expr = lowered_args.pop().expect("left");
                let left_vt = left_expr.result.expect("left vec");
                let right_vt = right_expr.result.expect("right vec");
                let left_slot = self.alloc_slot(left_vt);
                let right_slot = self.alloc_slot(right_vt);
                out.push(Statement::Bind {
                    slot: left_slot,
                    value: left_expr,
                });
                out.push(Statement::Bind {
                    slot: right_slot,
                    value: right_expr,
                });
                let mut elements = Vec::with_capacity(usize::from(lanes));
                for lane in 0..u32::from(lanes) {
                    let selector = (lane_mask >> (lane * 4)) & 0xF;
                    let (src_slot, src_vt, src_ty, src_lane) = if selector < u32::from(lanes) {
                        (left_slot, left_vt, arg_types[0], selector)
                    } else {
                        (
                            right_slot,
                            right_vt,
                            arg_types[1],
                            selector - u32::from(lanes),
                        )
                    };
                    let idx_expr = Expression::new(
                        ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(src_lane))),
                        Some(ValueType::plain(u64_scalar_type())),
                        source,
                    );
                    elements.push(self.build_index_place(
                        Expression::new(ExpressionKind::Slot(src_slot), Some(src_vt), source),
                        src_ty,
                        idx_expr,
                        false,
                        source,
                    )?);
                }
                Ok((
                    Expression::new(
                        ExpressionKind::Array {
                            elements: Arc::from(elements),
                        },
                        self.types.value_type(res_ext),
                        source,
                    ),
                    res_ext,
                ))
            }
            ChiSimdOp::PairedSingleMulAdd => {
                // PowerPC / Gekko Paired-Singles FMA: 2-lane f32 (`a * b + c`).
                // Lower via 4-lane padding -> native `PackedFloatTernaryOperation::FmaF32x4` -> extract [0, 1].
                let (
                    LoweredTypeKind::PackedVector { secrecy: sec_a, .. },
                    LoweredTypeKind::PackedVector { secrecy: sec_b, .. },
                    LoweredTypeKind::PackedVector { secrecy: sec_c, .. },
                ) = (
                    self.types.kind(arg_types[0]),
                    self.types.kind(arg_types[1]),
                    self.types.kind(arg_types[2]),
                )
                else {
                    return Err(
                        self.fail("PairedSingleMulAdd requires three f32x2 vectors", source)
                    );
                };
                let res_sec = sec_a.join(sec_b.join(sec_c));
                self.lower_padded_f32x2_op(
                    PackedIntegerOperation::FloatTernary(PackedFloatTernaryOperation::FmaF32x4),
                    lowered_args,
                    &arg_types,
                    res_sec,
                    source,
                    out,
                )
            }
            ChiSimdOp::Add
            | ChiSimdOp::Sub
            | ChiSimdOp::Mul
            | ChiSimdOp::Min
            | ChiSimdOp::Max
            | ChiSimdOp::BitAnd
            | ChiSimdOp::BitOr
            | ChiSimdOp::BitXor
            | ChiSimdOp::Fma => {
                let LoweredTypeKind::PackedVector {
                    element,
                    lanes,
                    secrecy: first_sec,
                    ..
                } = self.types.kind(arg_types[0])
                else {
                    return Err(self.fail("SIMD operation requires PackedVector operands", source));
                };
                let mut res_sec = first_sec;
                for &arg_ty in &arg_types[1..] {
                    if let LoweredTypeKind::PackedVector { secrecy, .. } = self.types.kind(arg_ty) {
                        res_sec = res_sec.join(secrecy);
                    }
                }

                // 1. Direct native Terminal Psi `PackedInteger` / `PackedFloat` operation match.
                if let Some(native_op) = match_native_packed_op(op, element, lanes) {
                    let res_ext = self
                        .types
                        .intern_packed_vector(element, lanes, res_sec)
                        .map_err(|msg| self.fail(msg, source))?;
                    let mut borrowed_operands = Vec::with_capacity(lowered_args.len());
                    for arg_expr in lowered_args {
                        let arg_vt = arg_expr.result.expect("packed vector");
                        let temp_slot = self.alloc_slot(arg_vt);
                        out.push(Statement::Bind {
                            slot: temp_slot,
                            value: arg_expr,
                        });
                        borrowed_operands.push(Expression::new(
                            ExpressionKind::Borrow {
                                access: ReferenceAccess::Shared,
                                place: Arc::new(Expression::new(
                                    ExpressionKind::Slot(temp_slot),
                                    Some(arg_vt),
                                    source,
                                )),
                                home: None,
                                window: None,
                            },
                            Some(arg_vt),
                            source,
                        ));
                    }
                    return Ok((
                        Expression::new(
                            ExpressionKind::PackedInteger {
                                obligations: Arc::from([]),
                                operation: native_op,
                                operands: Arc::from(borrowed_operands),
                            },
                            self.types.value_type(res_ext),
                            source,
                        ),
                        res_ext,
                    ));
                }

                // 2. 2-lane f32 (`f32x2`) float ops padded to `F32x4`.
                if element == ChiScalarType::F32 && lanes == 2 {
                    let padded_op = match op {
                        ChiSimdOp::Add => Some(PackedIntegerOperation::FloatBinary(
                            PackedFloatBinaryOperation::AddF32x4,
                        )),
                        ChiSimdOp::Sub => Some(PackedIntegerOperation::FloatBinary(
                            PackedFloatBinaryOperation::SubF32x4,
                        )),
                        ChiSimdOp::Mul => Some(PackedIntegerOperation::FloatBinary(
                            PackedFloatBinaryOperation::MulF32x4,
                        )),
                        ChiSimdOp::Min => Some(PackedIntegerOperation::FloatBinary(
                            PackedFloatBinaryOperation::MinF32x4,
                        )),
                        ChiSimdOp::Max => Some(PackedIntegerOperation::FloatBinary(
                            PackedFloatBinaryOperation::MaxF32x4,
                        )),
                        ChiSimdOp::Fma => Some(PackedIntegerOperation::FloatTernary(
                            PackedFloatTernaryOperation::FmaF32x4,
                        )),
                        ChiSimdOp::BitAnd
                        | ChiSimdOp::BitOr
                        | ChiSimdOp::BitXor
                        | ChiSimdOp::Splat
                        | ChiSimdOp::ExtractLane
                        | ChiSimdOp::InsertLane
                        | ChiSimdOp::Shuffle
                        | ChiSimdOp::PairedSingleMulAdd => None,
                    };
                    if let Some(native_op) = padded_op {
                        return self.lower_padded_f32x2_op(
                            native_op,
                            lowered_args,
                            &arg_types,
                            res_sec,
                            source,
                            out,
                        );
                    }
                }

                // 3. Checked lane-wise lowering for general integer SIMD lane counts.
                if element.is_integer() {
                    return self.lower_lanewise_integer_simd(
                        op,
                        element,
                        lanes,
                        res_sec,
                        lowered_args,
                        &arg_types,
                        source,
                        out,
                    );
                }

                Err(self.fail(
                    format!("unsupported SIMD op {op:?} on {element:?}x{lanes}"),
                    source,
                ))
            }
        }
    }

    fn lower_padded_f32x2_op(
        &mut self,
        native_f32x4_op: PackedIntegerOperation,
        lowered_args: Vec<Expression>,
        arg_types: &[ExternalTypeId],
        res_sec: ChiSecrecy,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let f32_ext = self
            .types
            .intern_scalar(ChiScalarType::F32, res_sec, ChiOverflowPolicy::Exact)
            .map_err(|msg| self.fail(msg, source))?;
        let f32_vt = self.types.value_type(f32_ext).expect("f32");
        let f32x4_ext = self
            .types
            .intern_packed_vector(ChiScalarType::F32, 4, res_sec)
            .map_err(|msg| self.fail(msg, source))?;
        let f32x4_vt = self.types.value_type(f32x4_ext).expect("f32x4");
        let f32x2_ext = self
            .types
            .intern_packed_vector(ChiScalarType::F32, 2, res_sec)
            .map_err(|msg| self.fail(msg, source))?;
        let f32x2_vt = self.types.value_type(f32x2_ext).expect("f32x2");

        let mut borrowed_f32x4 = Vec::with_capacity(lowered_args.len());
        for (arg_expr, &arg_ty) in lowered_args.into_iter().zip(arg_types.iter()) {
            let arg_vt = arg_expr.result.expect("f32x2");
            let arg_slot = self.alloc_slot(arg_vt);
            out.push(Statement::Bind {
                slot: arg_slot,
                value: arg_expr,
            });
            let mut lanes4 = Vec::with_capacity(4);
            for lane in 0..2u64 {
                let idx = Expression::new(
                    ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(lane))),
                    Some(ValueType::plain(u64_scalar_type())),
                    source,
                );
                lanes4.push(self.build_index_place(
                    Expression::new(ExpressionKind::Slot(arg_slot), Some(arg_vt), source),
                    arg_ty,
                    idx,
                    false,
                    source,
                )?);
            }
            for _ in 2..4 {
                lanes4.push(Expression::new(
                    ExpressionKind::Float(IeeeFloatValue::Binary32(0)),
                    Some(f32_vt),
                    source,
                ));
            }
            let pad_slot = self.alloc_slot(f32x4_vt);
            out.push(Statement::Bind {
                slot: pad_slot,
                value: Expression::new(
                    ExpressionKind::Array {
                        elements: Arc::from(lanes4),
                    },
                    Some(f32x4_vt),
                    source,
                ),
            });
            borrowed_f32x4.push(Expression::new(
                ExpressionKind::Borrow {
                    access: ReferenceAccess::Shared,
                    place: Arc::new(Expression::new(
                        ExpressionKind::Slot(pad_slot),
                        Some(f32x4_vt),
                        source,
                    )),
                    home: None,
                    window: None,
                },
                Some(f32x4_vt),
                source,
            ));
        }
        let packed_res = Expression::new(
            ExpressionKind::PackedInteger {
                obligations: Arc::from([]),
                operation: native_f32x4_op,
                operands: Arc::from(borrowed_f32x4),
            },
            Some(f32x4_vt),
            source,
        );
        let res4_slot = self.alloc_slot(f32x4_vt);
        out.push(Statement::Bind {
            slot: res4_slot,
            value: packed_res,
        });
        let mut res2_lanes = Vec::with_capacity(2);
        for lane in 0..2u64 {
            let idx = Expression::new(
                ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(lane))),
                Some(ValueType::plain(u64_scalar_type())),
                source,
            );
            res2_lanes.push(self.build_index_place(
                Expression::new(ExpressionKind::Slot(res4_slot), Some(f32x4_vt), source),
                f32x4_ext,
                idx,
                false,
                source,
            )?);
        }
        Ok((
            Expression::new(
                ExpressionKind::Array {
                    elements: Arc::from(res2_lanes),
                },
                Some(f32x2_vt),
                source,
            ),
            f32x2_ext,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_lanewise_integer_simd(
        &mut self,
        op: ChiSimdOp,
        element: ChiScalarType,
        lanes: u16,
        res_sec: ChiSecrecy,
        lowered_args: Vec<Expression>,
        arg_types: &[ExternalTypeId],
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Result<(Expression, ExternalTypeId), ExternalChiLowerError> {
        let res_ext = self
            .types
            .intern_packed_vector(element, lanes, res_sec)
            .map_err(|msg| self.fail(msg, source))?;
        let elem_ext = self
            .types
            .intern_scalar(element, res_sec, ChiOverflowPolicy::Exact)
            .map_err(|msg| self.fail(msg, source))?;
        let elem_vt = self.types.value_type(elem_ext);
        let bool_ext = self
            .types
            .intern_scalar(ChiScalarType::Bool8, res_sec, ChiOverflowPolicy::Exact)
            .map_err(|msg| self.fail(msg, source))?;
        let bool_vt = self.types.value_type(bool_ext);

        let mut arg_slots = Vec::with_capacity(lowered_args.len());
        for (arg_expr, &arg_ty) in lowered_args.into_iter().zip(arg_types.iter()) {
            let arg_vt = arg_expr.result.expect("packed vector");
            let slot = self.alloc_slot(arg_vt);
            out.push(Statement::Bind {
                slot,
                value: arg_expr,
            });
            arg_slots.push((slot, arg_vt, arg_ty));
        }

        let mut elements = Vec::with_capacity(usize::from(lanes));
        for lane in 0..u64::from(lanes) {
            let mut lane_vals = Vec::with_capacity(arg_slots.len());
            for &(slot, vt, ty) in &arg_slots {
                let idx = Expression::new(
                    ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(lane))),
                    Some(ValueType::plain(u64_scalar_type())),
                    source,
                );
                lane_vals.push(self.build_index_place(
                    Expression::new(ExpressionKind::Slot(slot), Some(vt), source),
                    ty,
                    idx,
                    false,
                    source,
                )?);
            }
            let lane_expr = match op {
                ChiSimdOp::Add => Expression::new(
                    ExpressionKind::Strict {
                        operation: Strict::Add,
                        policy: Some(Policy::Wrapping),
                        left: Arc::new(lane_vals[0].clone()),
                        right: Arc::new(lane_vals[1].clone()),
                    },
                    elem_vt,
                    source,
                ),
                ChiSimdOp::Sub => Expression::new(
                    ExpressionKind::Strict {
                        operation: Strict::Subtract,
                        policy: Some(Policy::Wrapping),
                        left: Arc::new(lane_vals[0].clone()),
                        right: Arc::new(lane_vals[1].clone()),
                    },
                    elem_vt,
                    source,
                ),
                ChiSimdOp::Mul => Expression::new(
                    ExpressionKind::Strict {
                        operation: Strict::Multiply,
                        policy: Some(Policy::Wrapping),
                        left: Arc::new(lane_vals[0].clone()),
                        right: Arc::new(lane_vals[1].clone()),
                    },
                    elem_vt,
                    source,
                ),
                ChiSimdOp::BitAnd => Expression::new(
                    ExpressionKind::Strict {
                        operation: Strict::BitwiseAnd,
                        policy: None,
                        left: Arc::new(lane_vals[0].clone()),
                        right: Arc::new(lane_vals[1].clone()),
                    },
                    elem_vt,
                    source,
                ),
                ChiSimdOp::BitOr => Expression::new(
                    ExpressionKind::Strict {
                        operation: Strict::BitwiseOr,
                        policy: None,
                        left: Arc::new(lane_vals[0].clone()),
                        right: Arc::new(lane_vals[1].clone()),
                    },
                    elem_vt,
                    source,
                ),
                ChiSimdOp::BitXor => Expression::new(
                    ExpressionKind::Strict {
                        operation: Strict::BitwiseXor,
                        policy: None,
                        left: Arc::new(lane_vals[0].clone()),
                        right: Arc::new(lane_vals[1].clone()),
                    },
                    elem_vt,
                    source,
                ),
                ChiSimdOp::Min | ChiSimdOp::Max => {
                    let cmp_op = if op == ChiSimdOp::Min {
                        Strict::Less
                    } else {
                        Strict::Greater
                    };
                    let cond = Expression::new(
                        ExpressionKind::Strict {
                            operation: cmp_op,
                            policy: None,
                            left: Arc::new(lane_vals[0].clone()),
                            right: Arc::new(lane_vals[1].clone()),
                        },
                        bool_vt,
                        source,
                    );
                    Expression::new(
                        ExpressionKind::ScalarSelect {
                            condition: Arc::new(cond),
                            when_true: Arc::new(lane_vals[0].clone()),
                            when_false: Arc::new(lane_vals[1].clone()),
                        },
                        elem_vt,
                        source,
                    )
                }
                ChiSimdOp::Fma => {
                    let prod = Expression::new(
                        ExpressionKind::Strict {
                            operation: Strict::Multiply,
                            policy: Some(Policy::Wrapping),
                            left: Arc::new(lane_vals[0].clone()),
                            right: Arc::new(lane_vals[1].clone()),
                        },
                        elem_vt,
                        source,
                    );
                    Expression::new(
                        ExpressionKind::Strict {
                            operation: Strict::Add,
                            policy: Some(Policy::Wrapping),
                            left: Arc::new(prod),
                            right: Arc::new(lane_vals[2].clone()),
                        },
                        elem_vt,
                        source,
                    )
                }
                ChiSimdOp::Splat
                | ChiSimdOp::ExtractLane
                | ChiSimdOp::InsertLane
                | ChiSimdOp::Shuffle
                | ChiSimdOp::PairedSingleMulAdd => unreachable!(),
            };
            elements.push(lane_expr);
        }
        Ok((
            Expression::new(
                ExpressionKind::Array {
                    elements: Arc::from(elements),
                },
                self.types.value_type(res_ext),
                source,
            ),
            res_ext,
        ))
    }
}

fn match_native_packed_op(
    op: ChiSimdOp,
    element: ChiScalarType,
    lanes: u16,
) -> Option<PackedIntegerOperation> {
    use PackedFloatBinaryOperation as FB;
    use PackedFloatTernaryOperation as FT;
    use PackedIntegerBinaryOperation as IB;
    match (op, element, lanes) {
        // Float32 x 4
        (ChiSimdOp::Add, ChiScalarType::F32, 4) => {
            Some(PackedIntegerOperation::FloatBinary(FB::AddF32x4))
        }
        (ChiSimdOp::Sub, ChiScalarType::F32, 4) => {
            Some(PackedIntegerOperation::FloatBinary(FB::SubF32x4))
        }
        (ChiSimdOp::Mul, ChiScalarType::F32, 4) => {
            Some(PackedIntegerOperation::FloatBinary(FB::MulF32x4))
        }
        (ChiSimdOp::Min, ChiScalarType::F32, 4) => {
            Some(PackedIntegerOperation::FloatBinary(FB::MinF32x4))
        }
        (ChiSimdOp::Max, ChiScalarType::F32, 4) => {
            Some(PackedIntegerOperation::FloatBinary(FB::MaxF32x4))
        }
        (ChiSimdOp::Fma, ChiScalarType::F32, 4) => {
            Some(PackedIntegerOperation::FloatTernary(FT::FmaF32x4))
        }
        // Float32 x 8
        (ChiSimdOp::Add, ChiScalarType::F32, 8) => {
            Some(PackedIntegerOperation::FloatBinary(FB::AddF32x8))
        }
        (ChiSimdOp::Sub, ChiScalarType::F32, 8) => {
            Some(PackedIntegerOperation::FloatBinary(FB::SubF32x8))
        }
        (ChiSimdOp::Mul, ChiScalarType::F32, 8) => {
            Some(PackedIntegerOperation::FloatBinary(FB::MulF32x8))
        }
        (ChiSimdOp::Min, ChiScalarType::F32, 8) => {
            Some(PackedIntegerOperation::FloatBinary(FB::MinF32x8))
        }
        (ChiSimdOp::Max, ChiScalarType::F32, 8) => {
            Some(PackedIntegerOperation::FloatBinary(FB::MaxF32x8))
        }
        (ChiSimdOp::Fma, ChiScalarType::F32, 8) => {
            Some(PackedIntegerOperation::FloatTernary(FT::FmaF32x8))
        }
        // Float64 x 2
        (ChiSimdOp::Add, ChiScalarType::F64, 2) => {
            Some(PackedIntegerOperation::FloatBinary(FB::AddF64x2))
        }
        (ChiSimdOp::Sub, ChiScalarType::F64, 2) => {
            Some(PackedIntegerOperation::FloatBinary(FB::SubF64x2))
        }
        (ChiSimdOp::Mul, ChiScalarType::F64, 2) => {
            Some(PackedIntegerOperation::FloatBinary(FB::MulF64x2))
        }
        (ChiSimdOp::Min, ChiScalarType::F64, 2) => {
            Some(PackedIntegerOperation::FloatBinary(FB::MinF64x2))
        }
        (ChiSimdOp::Max, ChiScalarType::F64, 2) => {
            Some(PackedIntegerOperation::FloatBinary(FB::MaxF64x2))
        }
        (ChiSimdOp::Fma, ChiScalarType::F64, 2) => {
            Some(PackedIntegerOperation::FloatTernary(FT::FmaF64x2))
        }
        // U32 x 4
        (ChiSimdOp::Add, ChiScalarType::U32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingAddU32x4))
        }
        (ChiSimdOp::Sub, ChiScalarType::U32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingSubU32x4))
        }
        (ChiSimdOp::Min, ChiScalarType::U32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::MinU32x4))
        }
        (ChiSimdOp::Max, ChiScalarType::U32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::MaxU32x4))
        }
        (ChiSimdOp::BitAnd, ChiScalarType::U32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::BitAndU32x4))
        }
        (ChiSimdOp::BitOr, ChiScalarType::U32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::BitOrU32x4))
        }
        (ChiSimdOp::BitXor, ChiScalarType::U32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::BitXorU32x4))
        }
        // I32 x 4
        (ChiSimdOp::Add, ChiScalarType::I32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingAddI32x4))
        }
        (ChiSimdOp::Sub, ChiScalarType::I32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingSubI32x4))
        }
        (ChiSimdOp::Mul, ChiScalarType::I32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingMulI32x4))
        }
        (ChiSimdOp::Min, ChiScalarType::I32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::MinI32x4))
        }
        (ChiSimdOp::Max, ChiScalarType::I32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::MaxI32x4))
        }
        (ChiSimdOp::BitAnd, ChiScalarType::I32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::BitAndI32x4))
        }
        (ChiSimdOp::BitOr, ChiScalarType::I32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::BitOrI32x4))
        }
        (ChiSimdOp::BitXor, ChiScalarType::I32, 4) => {
            Some(PackedIntegerOperation::Binary(IB::BitXorI32x4))
        }
        // I16 x 8
        (ChiSimdOp::Add, ChiScalarType::I16, 8) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingAddI16x8))
        }
        (ChiSimdOp::Sub, ChiScalarType::I16, 8) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingSubI16x8))
        }
        (ChiSimdOp::Mul, ChiScalarType::I16, 8) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingMulI16x8))
        }
        (ChiSimdOp::Min, ChiScalarType::I16, 8) => {
            Some(PackedIntegerOperation::Binary(IB::MinI16x8))
        }
        (ChiSimdOp::Max, ChiScalarType::I16, 8) => {
            Some(PackedIntegerOperation::Binary(IB::MaxI16x8))
        }
        (ChiSimdOp::BitAnd, ChiScalarType::I16, 8) => {
            Some(PackedIntegerOperation::Binary(IB::BitAndI16x8))
        }
        (ChiSimdOp::BitOr, ChiScalarType::I16, 8) => {
            Some(PackedIntegerOperation::Binary(IB::BitOrI16x8))
        }
        (ChiSimdOp::BitXor, ChiScalarType::I16, 8) => {
            Some(PackedIntegerOperation::Binary(IB::BitXorI16x8))
        }
        // U8 x 16
        (ChiSimdOp::Add, ChiScalarType::U8, 16) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingAddU8x16))
        }
        (ChiSimdOp::Sub, ChiScalarType::U8, 16) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingSubU8x16))
        }
        (ChiSimdOp::Min, ChiScalarType::U8, 16) => {
            Some(PackedIntegerOperation::Binary(IB::MinU8x16))
        }
        (ChiSimdOp::Max, ChiScalarType::U8, 16) => {
            Some(PackedIntegerOperation::Binary(IB::MaxU8x16))
        }
        (ChiSimdOp::BitAnd, ChiScalarType::U8, 16) => {
            Some(PackedIntegerOperation::Binary(IB::BitAndU8x16))
        }
        (ChiSimdOp::BitOr, ChiScalarType::U8, 16) => {
            Some(PackedIntegerOperation::Binary(IB::BitOrU8x16))
        }
        // U64 x 2
        (ChiSimdOp::Add, ChiScalarType::U64, 2) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingAddU64x2))
        }
        (ChiSimdOp::Sub, ChiScalarType::U64, 2) => {
            Some(PackedIntegerOperation::Binary(IB::WrappingSubU64x2))
        }
        (ChiSimdOp::BitXor, ChiScalarType::U64, 2) => {
            Some(PackedIntegerOperation::Binary(IB::BitXorU64x2))
        }
        _ => None,
    }
}

fn default_index_contract(
    primitive: CollectionPrimitive,
    extent: Option<ScalarTerm>,
) -> CollectionContract {
    let u64_type = u64_integer_type();
    let u64_scalar = u64_scalar_type();
    CollectionContract {
        primitive,
        requires: Arc::from([Proposition::LessThan(
            ScalarTerm::value(ValueId::new(1).expect("val1"), u64_scalar),
            ScalarTerm::ViewExtent {
                root: PlaceId::new(1).expect("place1"),
                path: Vec::new(),
                scalar_type: u64_type,
            },
        )]),
        ensures: Arc::from([]),
        extent,
    }
}

fn default_range_contract() -> CollectionContract {
    let u64_type = u64_integer_type();
    let u64_scalar = u64_scalar_type();
    CollectionContract {
        primitive: CollectionPrimitive::Range,
        requires: Arc::from([Proposition::Conjunction(vec![
            Proposition::LessOrEqual(
                ScalarTerm::value(ValueId::new(1).expect("val1"), u64_scalar),
                ScalarTerm::value(ValueId::new(2).expect("val2"), u64_scalar),
            ),
            Proposition::LessOrEqual(
                ScalarTerm::value(ValueId::new(2).expect("val2"), u64_scalar),
                ScalarTerm::ViewExtent {
                    root: PlaceId::new(1).expect("place1"),
                    path: Vec::new(),
                    scalar_type: u64_type,
                },
            ),
        ])]),
        ensures: Arc::from([]),
        extent: None,
    }
}
